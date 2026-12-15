//! TLC and CommunityModules operators that TLC implements in Java, evaluated in Rust when
//! the model is generated
//!
//! TLC evaluates an ASSUME, and every constant-level definition without parameters, once
//! before it computes a state. The operators here act on those evaluations the way TLC's
//! Java does: `ToString` formats a value as TLC prints it, `RandomElement` draws from a
//! seeded generator, `IOEnv` reads the generator's environment, the Json and CSV operators
//! read and write files, `Print` and `PrintT` print, and `TLCGet` and `TLCSet` read and
//! write TLC's registers and its configuration. Each draw, print and register write happens
//! inside a frame (an ASSUME, or a definition without parameters), which keeps it only when
//! the frame's value is a constant the generator memoizes for the whole model, as TLC
//! computes such a value once. A frame whose value depends on the state is evaluated again
//! for each state by TLC, so a draw inside it is refused and its prints are dropped with a
//! note. What an operator does for each state (`TLCGet("level")`, a register written while
//! exploring, printing a state's value) is refused here with the operator's name

use crate::cbor;
use crate::cv::module_error as eval_error;
use crate::cv::{CV, R, RecordMode, Sym};
use crate::stage::TlcOrder;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use warpspec_abi::effect_gate::{
    AfterSearch, EffectGate, FirstOwner, LiveStartup, PendingWrite, PostconditionRun,
    ProcessPermit, PublishOutput, SpeculativeLedger, SpeculativeRun, StartupHandle,
    WorldWritePermit,
};
warpspec_abi::effect_io!();
use warpspec_modules::fp64::Fp64;
use warpspec_sema::jvm::JvmPropertyError;
use warpspec_sema::model_type;
use warpspec_sema::overrides::{EnvironmentInit, JavaOverride, OverrideEffect};
pub use warpspec_sema::{CDOT_PROPERTY, JvmProfile, JvmProperties};
use warpspec_trace::gen_meta::Effect;
use warpspec_value::draw::{DrawCall, Input, StartupDraw};
use warpspec_value::file::{self, FileWas, Update};
use warpspec_value::val::TLC_LISTED_SUBSET_BASE;
use warpspec_value::{Budget, Interner};

/// What `TLCGet("config")` reports and where file operators resolve relative paths
#[derive(Clone, Debug)]
pub struct Config {
    /// The run's seed, which `TLCGet("config").seed` reports and `RandomElement` draws from
    pub seed: Seed,
    /// The polynomial TLC fingerprints states with, which `TLCGet("config").fingerprint`
    /// reports; None when the run did not give it, where TLC picks one at random
    pub fingerprint: Option<i64>,
    /// TLC's workers, which `TLCGet("config").worker` reports and each keep a copy of every
    /// register
    pub workers: Workers,
    /// The cfg's CHECK_DEADLOCK
    pub deadlock: bool,
    /// The directory relative file names are resolved against, TLC's working directory
    pub io_dir: PathBuf,
    /// What an earlier generator run over the same inputs saw: the contents files had before
    /// it wrote them, read in place of the files, and what the processes it ran gave, so this
    /// run sees what that one saw and runs nothing again
    pub replay: Option<Record>,
    /// Variables `IOEnv` reports differently from this process's environment, which the
    /// caller set for the generator alone (`None` removes one)
    pub env: Vec<(String, Option<String>)>,
    /// The model values the cfg defines, which CBOR's decoder reads back along with those a
    /// `TLCModelValue` call made, as TLC looks a decoded name up among the model values that
    /// exist
    pub models: BTreeSet<String>,
    /// Whether this run may write files and start processes
    pub effects: Effects,
    /// TLC's `-maxSetSize` bound on the sets it builds or lists (`TLCGlobals.setBound`)
    pub max_set_size: u64,
    /// How TLC runs the spec, which `TLCGet("config")` reports to every evaluation alike: at
    /// startup, as the model is generated, and after the run
    pub mode: RunMode,
    /// The Java system properties `TLCGet("-D...")` reads
    pub jvm: JvmProperties,
    /// Whether `--tlc-ints` enforces TLC's 32-bit integer and interval-size bounds
    pub tlc_ints: bool,
}

/// Whether a generator run may change what lies outside the spec
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Effects {
    /// Writes the files and starts the processes the constants call for, as TLC does
    #[default]
    Perform,
    /// Writes nothing and starts nothing (`--no-effects`), for a run over inputs an earlier
    /// run already did that for: a process must be in the record it replays
    Withhold,
}

/// How many workers TLC runs: a Java int, from 1 to 2^31 - 1, as TLC's `-workers` takes it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Workers(NonZeroU32);

impl Workers {
    /// TLC's default
    pub const ONE: Self = Self(NonZeroU32::MIN);

    /// `n` workers, when TLC can run that many
    pub fn new(n: u64) -> Option<Self> {
        u32::try_from(n)
            .ok()
            .filter(|&n| i32::try_from(n).is_ok())
            .and_then(NonZeroU32::new)
            .map(Self)
    }

    pub fn get(self) -> u32 {
        self.0.get()
    }
}

/// How TLC runs the spec, `TLCGet("config").mode` with the settings that mode reports
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RunMode {
    /// TLC's breadth-first search, `bfs`
    #[default]
    Bfs,
    /// TLC's depth-first iterative deepening (`DFIDModelChecker`): shares `AbstractChecker`'s
    /// `"bfs"` config record, but inherits `AbstractChecker`'s `-1` defaults for
    /// `distinct`, `generated`, `queue`, and `diameter`
    Dfid,
    /// TLC's random simulation, `simulate`, of up to `depth` steps a behavior; `num` is its
    /// `-simulate num`, the Java long it parsed, or Long.MAX_VALUE when not given, and None
    /// when no TLC run walks the run's behaviors on its workers
    Simulate { num: Option<i64>, depth: u64 },
}

/// Where the run's seed comes from, which decides what `TLCGet("config").seed` reports and
/// whether a draw on constants is one TLC could make
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Seed {
    /// None was given, so TLC picks one at random: `TLCGet("config").seed` is not known,
    /// and a draw, from seed 0's stream, is one TLC's random seed could give
    #[default]
    Random,
    /// warpspec picked it, for a simulation whose command line gave none, as TLC picks its
    /// own: it is reported, and a draw is one TLC's random seed could give
    Picked(u64),
    /// TLC uses the given seed for its enumerable values, independently of simulation choices
    Given(u64),
}

impl Seed {
    /// What `TLCGet("config").seed` reports
    fn reported(self) -> Option<u64> {
        match self {
            Seed::Random => None,
            Seed::Picked(s) | Seed::Given(s) => Some(s),
        }
    }

    /// The stream draws come from, so the generator's runs over the same inputs draw the same
    /// values
    fn stream(self) -> u64 {
        self.reported().unwrap_or(0)
    }
}

impl Default for Config {
    fn default() -> Self {
        Self {
            seed: Seed::Random,
            fingerprint: None,
            workers: Workers::ONE,
            deadlock: true,
            io_dir: PathBuf::from("."),
            replay: None,
            env: Vec::new(),
            models: BTreeSet::new(),
            effects: Effects::Perform,
            max_set_size: crate::cv::DEFAULT_MAX_SET_SIZE,
            mode: RunMode::Bfs,
            jvm: JvmProperties::default(),
            tlc_ints: false,
        }
    }
}

/// When TLC evaluates a `TLCGet`, which decides what each of its keys reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GetPhase {
    /// A POSTCONDITION, which reads the finished run
    Post,
    /// A definition a cfg substitution names, which TLC computes while it reads the spec,
    /// before its checker exists
    Parse,
    /// An ASSUME, a definition TLC computes before it, or the search
    Run,
}

/// A constant `TLCGet` argument as `TLCGetSet.TLCGetEval` tells it apart: a register's
/// index, a name, or anything else, which TLC refuses before it reads anything the checker
/// keeps, in every phase alike
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GetKey<'k> {
    /// A nonnegative integer, the index of a register
    Register(i64),
    /// A string, a named register, counter or setting
    Name(&'k str),
    /// Any other value, a negative integer included
    Invalid,
}

impl<'k> GetKey<'k> {
    /// What `k` names as `TLCGet`'s argument
    pub(crate) fn of(k: &'k CV) -> Self {
        match k {
            CV::Int(i) if *i >= 0 => Self::Register(*i),
            CV::Str(s) => Self::Name(s),
            _ => Self::Invalid,
        }
    }
}

/// TLC's error for a `TLCGet` argument that is no string or nonnegative integer
/// (`EC.TLC_MODULE_ARGUMENT_ERROR`), the core EvalException `TLCGetEval` throws, which a
/// search exits 75 on
pub(crate) fn invalid_get_key(k: impl std::fmt::Display) -> crate::cv::Fault {
    crate::cv::eval_error(format!(
        "The argument of TLCGet should be a nonnegative integer, but instead it is:\n{k}"
    ))
}

/// A field of `TLCGet("config")` whose value TLC reports but warpspec does not know
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unknown {
    /// TLC picks its seed at random unless the command line gives one
    Seed,
    /// TLC picks its fingerprint polynomial at random unless the command line gives one
    Fingerprint,
    /// TLC reports where it is installed, which only the Java process knows
    Install,
    /// A simulation whose behaviors in all no TLC run walks on its workers, each of which
    /// walks `-simulate num`
    Traces,
}

impl Unknown {
    /// Why reading the field is refused
    fn why(self) -> String {
        let picked = |field: &str, what: &str, option: String| {
            format!(
                "TLCGet(\"config\").{field}: TLC picks its {what} at random unless the command line gives one, so the value it reports is not known; give warpspec tlc {option}"
            )
        };
        match self {
            Unknown::Seed => picked("seed", "seed", "-seed N".into()),
            Unknown::Fingerprint => picked(
                "fingerprint",
                "fingerprint polynomial",
                format!("-fp N (0 to {})", crate::fp64::POLYS.len() - 1),
            ),
            Unknown::Install => "TLCGet(\"config\").install: TLC reports the directory its own installation runs from, which warpspec does not know".into(),
            Unknown::Traces => "TLCGet(\"config\").traces: TLC reports -simulate num times its workers, each of which walks num behaviors, and no num gives the behaviors this run walks on its threads; give --num-traces a multiple of --threads".into(),
        }
    }
}

/// What kind of evaluation a frame is, which decides what `TLCGet` reads there
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FrameKind {
    /// Tool.getActions evaluates arguments and domains on TLCState.Empty before checker creation
    ActionSplit,
    /// An ASSUME, which TLC evaluates with constant control: `TLCGet("level")` is 0 there
    Assume,
    /// A definition without parameters, constant when its value is memoized
    Def,
    /// A POSTCONDITION, evaluated once after the run with constant control, where
    /// `TLCGet`'s counters and `CounterExample` read the finished run
    Postcondition,
    /// The constant parts of the temporal formulas TLC evaluates once as it builds the
    /// liveness tableau, before the ASSUMEs, whose prints stand whether or not it then
    /// refuses a formula (`Liveness.astToLive`)
    Tableau,
}

/// TLCExt's `Trace` at one state: `states[span]`, the behavior from its initial state up to
/// that one, each a record of the variables
#[derive(Clone, Debug)]
pub struct Behavior {
    pub purpose: TracePurpose,
    pub states: std::rc::Rc<[CV]>,
    pub span: std::ops::Range<usize>,
}

/// Only a trace the check actually prints can write files or establish new string ranks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TracePurpose {
    Probe,
    View,
    Alias { known_order: bool, ordered: bool },
}

/// How a Java result adds strings to TLC's UniqueString table
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum JavaStrings {
    /// A single string returned by the method
    Text,
    /// A string for each child before its parent
    Svg,
    /// Standard output and error in constructor order
    ProcessRecord,
    /// The decoder interns as it reads the input
    Decoder,
    /// External input whose construction order is not available
    UnknownOrder,
}

impl JavaStrings {
    pub(crate) fn of(op: &str) -> Option<Self> {
        Some(match op {
            "SVG!SVGElemToString" => Self::Svg,
            "Json!ToJson" | "Json!ToJsonArray" | "Json!ToJsonObject" => Self::Text,
            "IOUtils!Serialize"
            | "IOUtils!Deserialize"
            | "IOUtils!IOExec"
            | "IOUtils!IOEnvExec"
            | "IOUtils!IOExecTemplate"
            | "IOUtils!IOEnvExecTemplate" => Self::ProcessRecord,
            "CBOR!FromCBOR" | "CBOR!CBORDeserialize" => Self::Decoder,
            "IOUtils!IOEnv" | "CSV!CSVRead" | "Json!JsonDeserialize" | "Json!ndJsonDeserialize" => {
                Self::UnknownOrder
            }
            _ => return None,
        })
    }
}

/// What a finished run tells its POSTCONDITIONs (TLC's `Tool.checkPostConditions`)
#[derive(Clone, Debug)]
pub struct Finished {
    /// The counters `TLCGet` reads by name (`distinct`, `diameter`, ...); one missing is
    /// undefined, as TLC's simulator leaves `distinct` undefined
    pub counters: BTreeMap<String, CV>,
    /// `TLCGet("stats")`, when the run counted it
    pub stats: Option<StatsRecord>,
    /// Why the run's counts are not known, which a read of one reports
    pub missing: Option<String>,
    /// `CounterExample`: `[state |-> {<<i, s>>}, action |-> {<<<<i, s>>, a, <<j, t>>>>}]`
    pub counter_example: CV,
    /// The `_POSSIBLE` witness counts as TLC's `_Possible!_Counts` gives them, a record from
    /// each predicate's name to its count, and its register on each worker; None when the cfg
    /// names no `_POSSIBLE`, and why they are unknown when the run did not count them as TLC
    /// does
    pub possible: Option<Result<crate::possible::Witnessed, String>>,
    /// Why the named registers the search wrote are not known, when the spec may write one
    /// outside its ASSUMEs, which `TLCGet("all:named")` would read
    pub named_unknown: Option<String>,
    /// Final numeric TLC registers from the search or unchanged since the ASSUMEs;
    /// each entry holds the parsed value or why it could not be parsed
    pub regs: Option<BTreeMap<i64, crate::cv::R<CV>>>,
}

/// `TLCGet("stats")` of a finished run: each field of TLC's record, in no order, with its
/// value or why warpspec cannot give TLC's. A record with an unknown field is never read
/// whole, as its domain or a printed copy would show the field missing, but its known
/// fields still read one at a time (`TLCGet("stats").levelmean`)
#[derive(Clone, Debug, Default)]
pub struct StatsRecord(Vec<(String, crate::cv::R<CV>)>);

impl StatsRecord {
    /// The record of `fields`
    pub fn new(fields: Vec<(String, crate::cv::R<CV>)>) -> Self {
        Self(fields)
    }

    /// The whole record, when every field is known
    fn whole(&self, order: &TlcOrder) -> R<CV> {
        let mut known = Vec::with_capacity(self.0.len());
        for (name, v) in &self.0 {
            match v {
                Ok(v) => known.push((name.clone(), v.clone())),
                Err(why) => {
                    return Err(format!(
                        "TLCGet(\"stats\") in a POSTCONDITION: its field {name} is not known: {why}"
                    )
                    .into());
                }
            }
        }
        order.try_record(known)
    }

    /// Field `name`, or None when TLC's record has no such field
    fn field(&self, name: &str) -> Option<R<CV>> {
        let (_, v) = self.0.iter().find(|(k, _)| k == name)?;
        Some(
            v.clone().map_err(|why| {
                format!("TLCGet(\"stats\").{name} in a POSTCONDITION: {why}").into()
            }),
        )
    }
}

impl Finished {
    /// `_Possible!_Counts`: the witness counts, or the empty function when the cfg names no
    /// `_POSSIBLE`, as TLC's Java gives them
    fn possible_counts(&self) -> R<CV> {
        match &self.possible {
            None => Ok(CV::Tup(Vec::new())),
            Some(Ok(w)) => Ok(w.counts.clone()),
            Some(Err(why)) => Err(format!("the _POSSIBLE counts in a POSTCONDITION: {why}").into()),
        }
    }

    /// `_POSSIBLE`'s register on each worker, None when the cfg names no `_POSSIBLE`
    fn possible_registers(&self) -> R<Option<&crate::possible::Registers>> {
        match &self.possible {
            None => Ok(None),
            Some(Ok(w)) => Ok(Some(&w.registers)),
            Some(Err(why)) => Err(format!("the _POSSIBLE counts in a POSTCONDITION: {why}").into()),
        }
    }
}

/// One evaluation that TLC performs once when its value is constant
#[derive(Clone)]
struct Frame {
    kind: FrameKind,
    /// What the frame evaluates, which names its `JavaTime` reads in a record
    name: String,
    /// The generator state of the enclosing frame, restored when this one ends
    outer_rng: u64,
    /// The operator that drew a value TLC computes anew at each evaluation (`RandomElement`,
    /// `JavaTime`) inside the frame, not yet settled by a constant frame
    drawn: Option<&'static str>,
    /// Lines printed inside the frame, kept when it settles
    prints: Vec<String>,
    /// Register writes inside the frame, kept when it settles
    writes: Vec<(CV, CV)>,
    /// Whether the frame read or wrote something TLC computes per evaluation (a search count
    /// or a register), so its value must not be memoized for the whole model
    volatile: bool,
    /// The operator behind a value read inside the frame that a definition drew once, which
    /// a definition the cfg substitutes for a constant draws again for itself
    via: Option<&'static str>,
    /// Whether TLC's computation of the frame at startup, before any checker holds a
    /// register, fails, as reading a register or writing a numbered one does there: TLC
    /// then computes the definition at each use, where its named writes land
    startup_fails: bool,
}

/// What a frame left behind, which the caller turns into a memo decision
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leave {
    /// The value can be reused for the whole model
    Memoize,
    /// A numbered write failed before checker creation, so TLC retries the body
    Retry,
    /// No reusable value was established
    Uncached,
}

/// A file write an ASSUME or a constant definition made, performed once the model is
/// generated
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Write {
    pub path: PathBuf,
    /// The bytes written: text for most writes, CBOR's encoding for CBORSerialize
    pub data: Vec<u8>,
    pub append: bool,
    /// Whether the write creates missing parent directories, as the Json module's do and
    /// CSVWrite does not
    pub mkdir: bool,
}

/// Why Java cannot open a file to write, as `FileOutputStream` says it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unwritable {
    /// A file where the path needs a directory
    FileOnPath,
    /// A directory where the file is
    DirAtPath,
    /// No directory where the file is, which nothing makes
    MissingParent,
}

impl Unwritable {
    /// The reason Java's exception gives, after the path
    pub fn reason(self) -> &'static str {
        match self {
            Self::FileOnPath => "Not a directory",
            Self::DirAtPath => "Is a directory",
            Self::MissingParent => "No such file or directory",
        }
    }
}

/// Files the interpreter changed before handing startup to the trace evaluator
#[derive(Debug, Default)]
pub struct StartupFiles(Snapshot);

impl StartupFiles {
    /// Saves the first value only, even when several writes target the same file
    pub fn before_write(&mut self, path: &Path) {
        self.0
            .entry(path.to_path_buf())
            .or_insert_with(|| on_disk_now(path));
    }

    /// The file part of the generator's startup record
    pub fn record(&self) -> Option<serde_json::Value> {
        (!self.0.is_empty()).then(|| serde_json::json!({"files": self.0}))
    }
}

/// What each file a run wrote held before it
pub type Snapshot = BTreeMap<PathBuf, FileWas>;

/// What a file held when the constants read it after a process ran, by [`Builtins`]'s key for
/// the read: a process may change any file, so only reading it tells
pub type Seen = BTreeMap<String, FileWas>;

/// A fact about the disk that a run looked up to resolve or check a path, which a process
/// may change as it may change a file's bytes
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Probe {
    /// Where a path that exists leads, links followed, or nothing for one that does not
    Canonical(Option<PathBuf>),
    /// Whether a path is a directory
    Dir(bool),
    /// Whether a path is itself a link, a dangling one included
    Link(bool),
    /// Whether opening a file that exists to write is denied
    Denied(bool),
    /// Identity before any subsequent process can replace or unlink the file
    Identity(file::Identity),
}

/// The disk facts a run looked up, by [`Builtins`]'s key for the lookup
pub type Probed = BTreeMap<String, Probe>;

/// What an IOUtils process run gave: its exit value, standard output and standard error
pub type Ran = (i64, String, String);

/// What each `JavaTime` read gave, by [`Builtins`]'s key for the read: the frame that read
/// it and which of that frame's reads it was
pub type Times = BTreeMap<String, i64>;

/// What a generator run saw outside the spec, which a second run over the same inputs reads
/// instead (`--io-record`, `--io-replay`)
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Record {
    /// What each file the run wrote held before it
    pub files: Snapshot,
    /// What each process the run started gave, by [`Builtins`]'s key for the call
    pub ran: BTreeMap<String, Ran>,
    /// What each file the run read after a process held then
    pub seen: Seen,
    /// What the run found looking up the paths it resolved and checked
    pub probed: Probed,
    /// What each `JavaTime` the run read gave, by [`Builtins`]'s key for the read
    pub times: Times,
}

impl Record {
    /// The record as JSON
    pub fn to_json(&self) -> R<String> {
        let v = serde_json::json!({
            "files": self.files,
            "ran": self.ran,
            "seen": self.seen,
            "probed": self.probed,
            "times": self.times,
        });
        serde_json::to_string(&v).map_err(|e| e.to_string().into())
    }

    /// A record [`Record::to_json`] wrote, where a part that is missing is empty, as a run
    /// that wrote, ran or read nothing leaves it
    pub fn from_json(text: &str) -> R<Record> {
        let v: serde_json::Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
        let serde_json::Value::Object(mut m) = v else {
            return Err(format!("an I/O record that is not a JSON object: {text}").into());
        };
        let mut part = |k: &str| m.remove(k).unwrap_or_else(|| serde_json::json!({}));
        let (files, ran, seen, probed, times) = (
            part("files"),
            part("ran"),
            part("seen"),
            part("probed"),
            part("times"),
        );
        if let Some(k) = m.keys().next() {
            return Err(format!(
                "an I/O record with the field {k:?}, which is none of files, ran, seen, probed and times"
            ).into());
        }
        let parse = |what: &str, e: serde_json::Error| format!("the I/O record's {what}: {e}");
        Ok(Record {
            files: serde_json::from_value(files).map_err(|e| parse("files", e))?,
            ran: serde_json::from_value(ran).map_err(|e| parse("ran", e))?,
            seen: serde_json::from_value(seen).map_err(|e| parse("seen", e))?,
            probed: serde_json::from_value(probed).map_err(|e| parse("probed", e))?,
            times: serde_json::from_value(times).map_err(|e| parse("times", e))?,
        })
    }
}

/// What evaluating the constants did outside the model: lines printed, files written, and
/// what was read from outside the spec, so a cached generation must not stand in for it
#[derive(Clone, Debug, Default)]
pub struct Io {
    flushed: (usize, Snapshot),
    /// Lines TLC prints before its search, in order
    pub printed: Vec<String>,
    /// File writes, in order
    pub writes: Vec<Write>,
    /// What the evaluation read or did that another run may see differently, such as
    /// reading the environment (IOEnv) or writing out.csv
    pub effects: Vec<Effect>,
    /// What each process the evaluation started gave, which a second run replays
    pub ran: BTreeMap<String, Ran>,
    /// What each file the evaluation read after a process held then, which a second run
    /// replays
    pub seen: Seen,
    /// What each disk lookup found, which a second run replays
    pub probed: Probed,
    /// What each `JavaTime` read gave, which a second run replays
    pub times: Times,
}

impl Io {
    pub(crate) fn record_line(&mut self, line: String) {
        GENERATION.with_borrow_mut(|run| run.print(&mut self.printed, line));
    }

    /// Only a process can have flushed queued writes before generation stopped
    pub fn applied_effects(&self) -> Vec<Effect> {
        let mut applied = self.flushed.0;
        self.effects
            .iter()
            .filter(|e| match e {
                Effect::Writes(_) if applied > 0 => {
                    applied -= 1;
                    true
                }
                Effect::Writes(_) | Effect::Prints => false,
                _ => true,
            })
            .cloned()
            .collect()
    }

    /// Performs a settled postcondition's output under its single authority
    pub fn stage_post(
        &mut self,
        post: &mut warpspec_abi::effect_gate::PostconditionRun,
        pending: &mut FinalizerWrites,
        prior: usize,
    ) -> Result<(), warpspec_abi::effect_gate::EffectGateError> {
        use warpspec_abi::effect_gate::ExternalEffect;
        // processes have already consumed their permits at launch
        let result = (|| {
            for write in self.writes.drain(prior..) {
                pending.push(post.authorize_write()?, write);
            }
            post.emit_all(self.printed.iter().map(|_| ExternalEffect::Print))
        })();
        result.inspect_err(|_| crate::meta::withheld())?;
        Ok(())
    }

    /// What the evaluation read, for a run that performs none of its writes
    pub fn reads(&self) -> Record {
        Record {
            files: Snapshot::new(),
            ran: self.ran.clone(),
            seen: self.seen.clone(),
            probed: self.probed.clone(),
            times: self.times.clone(),
        }
    }

    /// Performs the file writes, returning what each written file held before (`None` when
    /// it did not exist) and what the processes gave, which a later run over the same inputs
    /// reads instead
    pub fn apply(&self) -> R<Record> {
        // writes a process run already performed, as TLC had performed them by then
        let (done, mut before) = self.flushed.clone();
        apply_writes(&self.writes[done.min(self.writes.len())..], &mut before)?;
        Ok(Record {
            files: before,
            ran: self.ran.clone(),
            seen: self.seen.clone(),
            probed: self.probed.clone(),
            times: self.times.clone(),
        })
    }
}

/// Performs `writes`, adding to `before` what each file held before the first of them
fn apply_writes(writes: &[Write], before: &mut Snapshot) -> R<()> {
    for w in writes {
        before
            .entry(w.path.clone())
            .or_insert_with(|| on_disk_now(&w.path));
        GENERATION.with_borrow_mut(|run| {
            let (gate, start) = run.live()?;
            let permit = gate.authorize_write(start).map_err(|e| e.to_string())?;
            w.apply(permit)
        })?;
    }
    Ok(())
}

impl Write {
    fn pending(&self) -> file::Write<'_> {
        file::Write {
            path: &self.path,
            data: &self.data,
            update: if self.append {
                Update::Append
            } else if self.mkdir {
                Update::ReplaceWithParents
            } else {
                Update::Replace
            },
        }
    }

    fn apply(&self, permit: WorldWritePermit<'_>) -> R<()> {
        let mode = if self.append {
            effect_io::WriteMode::Append
        } else {
            effect_io::WriteMode::Replace
        };
        effect_io::write_with_options(permit, &self.path, &self.data, mode, self.mkdir)
            .map_err(|e| format!("{}: {e}", self.path.display()).into())
    }
}

// generator rounds share one startup owner and the same replay records
enum Generation {
    Live(EffectGate, LiveStartup),
    Private(SpeculativeLedger),
}

impl Generation {
    fn new(private: bool) -> Self {
        let mut gate = EffectGate::new(AfterSearch::Nothing).expect("generator gate");
        if private {
            return Self::Private(gate.speculative_ledger(SpeculativeRun::Generation));
        }
        let grant = gate
            .grant_live(FirstOwner::Compiled)
            .expect("fresh generator");
        let StartupHandle::Perform(start) =
            gate.begin_startup(grant.authority).expect("first startup")
        else {
            unreachable!()
        };
        Self::Live(gate, start)
    }

    fn live(&mut self) -> R<(&mut EffectGate, &LiveStartup)> {
        match self {
            Self::Live(gate, start) => Ok((gate, start)),
            Self::Private(_) => {
                crate::meta::withheld();
                Err("a speculative generation cannot change the world".into())
            }
        }
    }

    fn print(&mut self, lines: &mut Vec<String>, line: String) {
        match self {
            Self::Live(gate, start) => gate
                .authorize_print(start)
                .expect("generator owns startup")
                .buffer(lines, line),
            Self::Private(ledger) => ledger.buffer_print(lines, line),
        }
    }
}

/// External observations that must survive a retry of the same generation
#[derive(Default)]
pub(crate) struct DiskReplay {
    /// What each process the generator started gave, by call key: the generator stages the
    /// model in several rounds, and TLC runs each call once
    ran: BTreeMap<String, Ran>,
    /// How many of a round's file writes a process run performed early, as TLC writes before
    /// it starts a process, and what those files held before them
    flushed: (usize, Snapshot),
    /// What each file read after a process held then, by read key: a later round must see
    /// what the first saw, though the disk has moved on since
    seen: Seen,
    /// What each disk lookup found, by lookup key, for the same reason
    probed: Probed,
    /// What each `JavaTime` read gave, by read key: TLC reads the clock once, and a later
    /// round that read it again could pass a process another command
    times: Times,
}

/// Whether `p` leads to something other than a file or a directory: a pipe, socket or
/// device, whose read takes what it gives from every later reader
fn is_special(p: &Path) -> bool {
    std::fs::metadata(p).is_ok_and(|m| !m.is_file() && !m.is_dir())
}

/// The refusal of reading `p` where it is no regular file: TLC opens it each time it
/// evaluates the read, taking what it holds then, which a generation that reads it once,
/// or a run before it that read it, cannot reproduce
fn special_refusal(p: &Path, op: &str) -> String {
    format!(
        "{op} reading {}, which is no regular file, so reading it takes what it holds from every later reader",
        p.display()
    )
}

/// What file `p` holds on disk now, opening no pipe, socket or device, whose read would
/// take what it holds
fn on_disk_now(p: &Path) -> FileWas {
    if p.is_dir() {
        return FileWas::Dir;
    }
    if is_special(p) {
        return FileWas::Unreadable("no regular file".into());
    }
    match std::fs::read(p) {
        Ok(b) => FileWas::Bytes(b),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => FileWas::Missing,
        Err(e) => FileWas::Unreadable(e.to_string()),
    }
}

/// Read-only capability for pure, probe, and speculative evaluation contexts.
///
/// Wraps only an immutable shared reference (`&'b Builtins`): `&mut Builtins` is statically
/// unreachable, so no `Print`, `PrintT`, `TLCSet`, `IOExec`, file write, or RNG draw can ever
/// execute through this type.
#[derive(Clone, Copy)]
pub struct PureBuiltins<'b>(&'b Builtins);

impl<'b> PureBuiltins<'b> {
    pub fn new(builtins: &'b Builtins) -> Self {
        Self(builtins)
    }
}

/// Effectful capability owning shared mutable access to [`Builtins`].
///
/// Only effectful evaluation contexts hold an [`EffectBuiltins`]; entering a pure probe
/// borrows `&Builtins` immutably for the probe's scope so no mutation is reachable statically
/// or dynamically.
#[derive(Clone, Default)]
pub struct EffectBuiltins(Rc<RefCell<Builtins>>);

/// Return the postcondition to its gate on every evaluator exit
pub(crate) struct PostScope<'a> {
    builtins: EffectBuiltins,
    slot: &'a mut Option<PostconditionRun>,
}

impl Drop for PostScope<'_> {
    fn drop(&mut self) {
        *self.slot = self.builtins.0.borrow_mut().post.take();
    }
}

impl EffectBuiltins {
    pub(crate) fn enter_post<'a>(&self, slot: &'a mut Option<PostconditionRun>) -> PostScope<'a> {
        self.0.borrow_mut().post = Some(slot.take().expect("postcondition owner"));
        PostScope {
            builtins: self.clone(),
            slot,
        }
    }


    pub(crate) fn for_session(
        config: Config,
        order: TlcOrder,
        session: &crate::ctx::GenSession,
    ) -> Self {
        let mut builtins = Builtins::new(config, order);
        builtins.disk = session.disk.clone();
        builtins.meta = session.meta.clone();
        Self(Rc::new(RefCell::new(builtins)))
    }

    pub fn cdot_disabled(&self) -> Option<String> {
        self.0.borrow().cdot_disabled()
    }

    pub fn workers(&self) -> Workers {
        self.0.borrow().workers()
    }

    /// The mode TLC uses to set up the checker or simulator
    pub fn run_mode(&self) -> RunMode {
        self.0.borrow().config.mode
    }

    pub fn value_vec_bound(&self) -> u64 {
        self.0.borrow().value_vec_bound()
    }

    pub fn int_registers(&self) -> Vec<(i64, CV)> {
        self.0.borrow().int_registers()
    }

    pub fn named_register(&self, k: &str) -> Option<CV> {
        self.0.borrow().named_register(k)
    }

    pub fn skipped_prints(&self) -> u64 {
        self.0.borrow().skipped_prints()
    }

    pub(crate) fn seeded(&self) -> bool {
        matches!(self.0.borrow().config.seed, Seed::Given(_))
    }

    pub fn enter(&self, kind: FrameKind, name: &str) {
        self.0.borrow_mut().enter(kind, name);
    }

    /// Starts a separate draw stream for a dependency whose slot is still pending
    pub fn enter_definition(&self, def: &str, pending: bool) -> String {
        self.0.borrow_mut().enter_definition(def, pending)
    }

    pub fn leave(&self, constant: bool, name: &str) -> R<Leave> {
        self.0.borrow_mut().leave(constant, name)
    }

    pub fn read_def(&self, def: &str) {
        self.0.borrow_mut().read_def(def);
    }

    pub fn set_startup(&self, on: bool) {
        self.0.borrow_mut().set_startup(on);
    }

    /// IOUtils interns every entry, even if no use needs the whole record
    pub(crate) fn load_environment(&self) -> R<()> {
        let mut b = self.0.borrow_mut();
        b.java_effect(JavaOverride::IoEnv)?;
        b.startup_environment()?;
        Ok(())
    }

    /// A failed input conversion is final even for an unused definition
    pub(crate) fn check_startup_records(&self) -> R<()> {
        self.0
            .borrow()
            .record_stop
            .get()
            .cloned()
            .map_or(Ok(()), Err)
    }

    pub fn set_substituting(&self, on: bool) {
        self.0.borrow_mut().set_substituting(on);
    }

    pub fn set_finished(&self, run: Finished) {
        self.0.borrow_mut().set_finished(run);
    }

    pub fn set_trace(&self, trace: Option<Behavior>) {
        self.0.borrow_mut().set_trace(trace);
    }

    pub fn take_failed(&self) -> bool {
        self.0.borrow_mut().take_failed()
    }

    pub fn take_missed(&self) -> Option<String> {
        self.0.borrow_mut().take_missed()
    }

    pub fn take_io(&self) -> Io {
        self.0.borrow_mut().take_io()
    }

    pub fn replace_io(&self, io: Io) -> Io {
        self.0.borrow_mut().replace_io(io)
    }

    pub fn take_notes(&self) -> Vec<String> {
        self.0.borrow_mut().take_notes()
    }

    pub fn record_print(&self, line: String) {
        self.0.borrow_mut().record_print(line);
    }

    pub(crate) fn replay_draws(&self, draws: Vec<StartupDraw<CV>>) {
        self.0.borrow_mut().enumerable = DrawStream::Replay(draws.into());
    }

    pub(crate) fn check_draw_order(&self) -> R<()> {
        match &self.0.borrow().enumerable {
            DrawStream::Lost(reason) | DrawStream::Mismatch(reason) => Err(reason.clone().into()),
            _ => Ok(()),
        }
    }

    pub(crate) fn finish_draws(&self) -> R<()> {
        let mut b = self.0.borrow_mut();
        if let DrawStream::Mismatch(reason) = &b.enumerable {
            return Err(reason.clone().into());
        }
        if let DrawStream::Replay(draws) = &b.enumerable {
            if !draws.is_empty() {
                return Err("startup replay did not consume every random draw".into());
            }
            b.enumerable = DrawStream::Lost("a fresh random draw after startup replay".into());
        }
        Ok(())
    }

    pub fn replaying(&self, seen: Option<Record>) -> (Option<Record>, Effects) {
        self.0.borrow_mut().replaying(seen)
    }

    /// Routes reads and writes of the search dump to the search's private file
    pub fn stage_dump(&self, path: &str, stage: PathBuf) -> R<()> {
        let mut b = self.0.borrow_mut();
        let target = b.path(path, "-dump")?;
        b.dump = Some((target, stage));
        Ok(())
    }

    pub fn replayed(&self, state: (Option<Record>, Effects), purpose: ReplayPurpose) {
        self.0.borrow_mut().replayed(state, purpose);
    }

    pub fn dump_trace(
        &self,
        path: &str,
        shown: &str,
        text: &str,
        mkdirs: bool,
    ) -> R<Result<(), Unwritable>> {
        self.0.borrow_mut().dump_trace(path, shown, text, mkdirs)
    }
}

/// Type-level pure-vs-effectful evaluation capability over [`Builtins`].
///
/// Implemented by [`EffectBuiltins`] (effectful passes, where `&mut Builtins` is reachable)
/// and [`PureBuiltins`] (pure/probe/speculative passes, where `&mut Builtins` is statically
/// unreachable).
pub trait BuiltinsAccess: Sized + Clone {
    const IS_PURE: bool;

    /// Read-only access to pure configuration, ordering, and formatting queries.
    fn read_builtins<T>(&self, f: impl FnOnce(&Builtins) -> T) -> T;

    /// Effectful access to `&mut Builtins`. Always returns `None` on [`PureBuiltins`].
    fn with_effects<T>(&self, f: impl FnOnce(&mut Builtins) -> T) -> Option<T>;
}

impl BuiltinsAccess for EffectBuiltins {
    const IS_PURE: bool = false;

    #[inline]
    fn read_builtins<T>(&self, f: impl FnOnce(&Builtins) -> T) -> T {
        f(&self.0.borrow())
    }

    #[inline]
    fn with_effects<T>(&self, f: impl FnOnce(&mut Builtins) -> T) -> Option<T> {
        Some(f(&mut self.0.borrow_mut()))
    }
}

impl BuiltinsAccess for PureBuiltins<'_> {
    const IS_PURE: bool = true;

    #[inline]
    fn read_builtins<T>(&self, f: impl FnOnce(&Builtins) -> T) -> T {
        f(self.0)
    }

    #[inline]
    fn with_effects<T>(&self, _f: impl FnOnce(&mut Builtins) -> T) -> Option<T> {
        None
    }
}

/// Holds a generation round's prints and writes from the constants TLC computes at startup
/// on, the first thing it evaluates. Dropped on the round's failure, it keeps them for
/// the generation session, as TLC printed and wrote them before it stopped, wherever the round fails:
/// an ASSUME, Init, a constant invariant or the generator's own refusal
pub struct KeepIo<'s>(Option<EffectBuiltins>, &'s RefCell<Option<Io>>);

impl<'s> KeepIo<'s> {
    pub fn new(builtins: &EffectBuiltins, session: &'s crate::ctx::GenSession) -> Self {
        // a stale round's would stand for this one's
        session.failed_io.take();
        KeepIo(Some(builtins.clone()), &session.failed_io)
    }

    /// The round's prints and writes for its report, as the round succeeded
    pub fn done(mut self) -> Io {
        self.0.take().map(|b| b.take_io()).unwrap_or_default()
    }
}

impl Drop for KeepIo<'_> {
    fn drop(&mut self) {
        if let Some(b) = self.0.take() {
            let io = b.take_io();
            self.1.replace(Some(io));
        }
    }
}

enum DrawStream {
    Ready(warpspec_sema::jvm::EnumerableRandom),
    Lost(String),
    Mismatch(String),
    Replay(std::collections::VecDeque<StartupDraw<CV>>),
}

impl Default for DrawStream {
    fn default() -> Self {
        Self::Ready(Default::default())
    }
}

impl DrawStream {
    fn index(&mut self, size: usize) -> R<usize> {
        match self {
            Self::Ready(rng) => Ok(rng.index(size)),
            Self::Lost(reason) | Self::Mismatch(reason) => Err(reason.clone().into()),
            Self::Replay(_) => Err("cannot draw from a replay stream".into()),
        }
    }
}

/// The generation-time state of the Java-implemented operators.
///
/// All effectful state is stored without interior mutability so mutating operations (`Print`,
/// `PrintT`, `TLCSet`, `IOExec`, file writes, RNG draws, frame commits) require `&mut self`,
/// making them statically unreachable through [`PureBuiltins`].
#[derive(Default)]
pub struct Builtins {
    post: Option<PostconditionRun>,
    meta: Rc<crate::meta::MetaSink>,
    disk: Rc<RefCell<DiskReplay>>,
    config: Config,
    /// Replay record overriding `config.replay` during startup replay
    replay: Option<Record>,
    /// Effect mode overriding `config.effects` during startup replay
    effects: Effects,
    /// SplitMix64 state
    rng: u64,
    enumerable: DrawStream,
    frames: Vec<Frame>,
    /// TLC's registers as `TLCSet` left them in the ASSUMEs, by index or `"s:"` name
    registers: BTreeMap<CV, CV>,
    /// Lines printed by settled frames, file writes and effects
    io: Io,
    /// Notes for the model's header, such as a print that is not shown
    notes: Vec<String>,
    env: Option<BTreeMap<String, String>>,
    /// Whether the definitions TLC computes before the ASSUMEs are being evaluated, where a
    /// file write happens as in an ASSUME
    startup: bool,
    /// A record that cannot be represented in any compiled model
    record_stop: std::cell::OnceCell<crate::cv::Fault>,
    /// Whether a definition the cfg substitutes for a constant is being evaluated as TLC
    /// computes it while it reads the spec, before its checker exists
    substituting: bool,
    /// Whether a builtin failed the way TLC's Java fails, since the last `take_failed`
    failed: bool,
    /// How many prints were evaluated where nothing is printed, such as for each state
    skipped_prints: u64,
    /// Memoized definitions whose value came from a draw, with the operator that drew
    drawn: BTreeMap<String, &'static str>,
    /// How many register reads and writes and draws there have been, which TLC performs at
    /// each evaluation, so a value computed while this changed must not be reused
    uncached: u64,
    /// How many times a substituted definition has been evaluated afresh, which names each
    /// evaluation's random stream
    fresh: u64,
    /// Whether definitions are being evaluated again rather than read from their values, as
    /// TLC computes a definition the cfg substitutes for a constant
    redrawing: bool,
    /// Memoized definitions that read a value another definition drew, with the operator
    /// that drew it
    via: BTreeMap<String, &'static str>,
    /// The finished run a POSTCONDITION reads
    finished: Option<Finished>,
    /// `Trace` where it is known: the states from an initial state to the one an ALIAS is
    /// evaluated on, each a record of the variables, as a range of the states of every trace
    /// so that no state is copied unless `Trace` is read
    trace: Option<Behavior>,
    /// How many times this round has started each process, which tells a call's run from
    /// an earlier identical one that TLC also performs
    runs: BTreeMap<String, usize>,
    /// The last process this round started, after which the files are as it left them
    last_run: Option<LastRun>,
    /// The model values `TLCModelValue` made, which CBOR's decoder reads back
    made_models: BTreeSet<String>,
    /// The records TLC's Java built, each with its fields in the order the Java lists them
    java_records: Vec<(CV, Vec<String>)>,
    /// The field names, sorted by their text, of each record the spec or the Java built
    /// with its fields out of TLC's order of names, which TLC holds in that order until it
    /// normalizes the record (`HeldFields`); only grows, a probe's included
    unsorted: BTreeSet<Vec<String>>,
    /// Shapes built out of order as records, not only as functions normalized by toRcd
    unsorted_records: BTreeSet<Vec<String>>,
    /// The order TLC prints the members of sets, records and functions in
    order: TlcOrder,
    /// How many times each frame has read `JavaTime`, which keys each read in a record
    time_reads: BTreeMap<String, usize>,
    /// Whether this evaluation reproduces the check's startup or computes afresh
    mode: Replay,
    /// How many startup writes were recorded during `Replay::Startup` and are already on disk
    /// from the check's generation, so `Replay::AfterCheck` does not overlay or re-flush them
    startup_writes: usize,
    /// The search dump is visible to finalizers before publication
    dump: Option<(PathBuf, PathBuf)>,
    /// The first read or process a startup replay found no record of, which it did not
    /// perform live
    missed: Option<String>,
}

/// Whether an evaluation reproduces what the check's generation did at startup
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Replay {
    /// Reads the clock and starts processes the record lacks, as a generation does
    #[default]
    Live,
    /// Repeats the check's startup for an evaluation after the check: TLC read the clock
    /// and ran each process once, before its search, so every one comes from the
    /// `--io-replay` record and one missing from it stops the evaluation
    Startup,
    /// After startup replay has finished in an after-check evaluation (`POSTCONDITION`, `ALIAS`,
    /// `--explain-error`): reads live disk, clock, and processes instead of the stale startup
    /// `--io-replay` snapshot, overlaying only writes made after startup replay ended
    AfterCheck(ReplayPurpose),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvaluationPhase {
    Once,
    Replay,
    Search,
}

impl Replay {
    fn after_startup(self) -> bool {
        matches!(self, Self::AfterCheck(_))
    }
}

/// Whether staging follows a real evaluation or inspects possible error paths
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayPurpose {
    /// A missed effect invalidates the trace or witness
    Evaluate,
    /// Staging visits branches past the first failure, which TLC never evaluated
    Diagnose,
}

/// A process a round started, after which a file holds what the disk held then plus the
/// writes recorded since
#[derive(Clone, Copy, Debug)]
struct LastRun {
    /// How many processes the round had started, counting this one
    count: usize,
    /// How many file writes the round had recorded when it started, all on disk by then
    writes: usize,
}

/// The TLC module's operators, evaluated natively unless a definition of the same name
/// shadows them
pub const TLC_OPS: &[&str] = &[
    "ToString",
    "RandomElement",
    "TLCGet",
    "TLCSet",
    "TLCEval",
    "JavaTime",
    "SortSeq",
    "Permutations",
];

impl Builtins {
    pub fn new(mut config: Config, order: TlcOrder) -> Self {
        let replay = config.replay.take();
        let effects = config.effects;
        Self {
            rng: config.seed.stream(),
            enumerable: DrawStream::Ready(warpspec_sema::jvm::EnumerableRandom::new(
                config.seed.stream(),
            )),
            config,
            replay,
            effects,
            order,
            ..Default::default()
        }
    }

    /// Why TLC would refuse to evaluate action composition under the run's Java system
    /// properties, or `None` when it evaluates it
    pub fn cdot_disabled(&self) -> Option<String> {
        self.config.jvm.cdot_disabled()
    }

    /// TLC's `-maxSetSize`
    pub fn max_set_size(&self) -> u64 {
        self.config.max_set_size
    }

    /// The most members TLC's `ValueVec` holds before it checks `-maxSetSize`: it starts at
    /// capacity 10 and checks the bound only when it grows, so it holds
    /// `max(10, max_set_size)` members before failing with `(>max_set_size)`
    pub fn value_vec_bound(&self) -> u64 {
        self.config.max_set_size.max(10)
    }

    /// Refuses `op` (`TLCEval` or `ToString`) on `v` when it lists a set of more members than
    /// TLC's `ValueVec` bound: TLC fails listing such a set it holds described, as it holds
    /// `S \X T` or `[S -> T]`, and lists none it holds as members, as it holds `{1, 2}`,
    /// which the generator's constant values do not tell apart. `nested` says whether `op`
    /// lists the sets inside `v` too, as `ToString` does writing them
    pub fn within_listing_bound(&self, v: &CV, op: &str, nested: bool) -> R<()> {
        let bound = u128::from(self.value_vec_bound());
        let refuse = |n: Option<u128>| -> R<()> {
            let n = n.map_or_else(|| "too many".to_string(), |n| n.to_string());
            Err(format!(
                "{op} of a set of {n} members, past -maxSetSize {}, which TLC lists or not \
                 depending on how it built the set",
                self.max_set_size()
            )
            .into())
        };
        match v {
            CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_) => Ok(()),
            CV::Set(xs) => {
                if xs.len() as u128 > bound {
                    return refuse(Some(xs.len() as u128));
                }
                if nested {
                    xs.iter()
                        .try_for_each(|x| self.within_listing_bound(x, op, nested))?;
                }
                Ok(())
            }
            CV::Tup(xs) if nested => xs
                .iter()
                .try_for_each(|x| self.within_listing_bound(x, op, nested)),
            CV::Rec(fs) | CV::ReplayRecord(fs) if nested => fs
                .iter()
                .try_for_each(|(_, x)| self.within_listing_bound(x, op, nested)),
            CV::Fun(kv) if nested => kv.iter().try_for_each(|(k, x)| {
                self.within_listing_bound(k, op, nested)?;
                self.within_listing_bound(x, op, nested)
            }),
            CV::Tup(_) | CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_) => Ok(()),
            CV::Sym(sym) => match &**sym {
                // TLC never lists these, and lists an interval or `SUBSET S` with no
                // `ValueVec` (`IntervalValue` and `SubsetValue` size their lists exactly)
                Sym::Nat | Sym::Int | Sym::Str | Sym::Any | Sym::Interval(..) => Ok(()),
                Sym::Seq(e) | Sym::Subset(e) if nested => self.within_listing_bound(e, op, nested),
                Sym::Seq(_) | Sym::Subset(_) => Ok(()),
                Sym::Product(_)
                | Sym::FuncSet(..)
                | Sym::RecSet(_)
                | Sym::Cup(_)
                | Sym::Union(_)
                | Sym::Diff(..)
                | Sym::Unlisted(_)
                | Sym::Perms(_) => match v.count() {
                    Some(n) if n <= bound => Ok(()),
                    // an infinite set is TLC's error however TLC built it, which `op`
                    // raises itself
                    None if v.is_finite_shape() == Some(false) => Ok(()),
                    n => refuse(n),
                },
            },
        }
    }

    /// `v`, held as `held`, as TLC's `ToString` writes it, in TLC's order: TLC lists a set
    /// it holds described before it writes it, failing where counting or listing the set
    /// fails (`ToString(Nat \cup {0})`), where [`Builtins::held_string`] writes it as an
    /// expression. A set past `-maxSetSize`, which TLC may fail to list, is refused
    pub fn tlc_string_strict(&self, v: &CV, held: &HeldFields) -> R<String> {
        self.within_listing_bound(v, "ToString", true)?;
        check_strict_string(v)?;
        self.held_string(v, held)
    }

    /// `v` as `Print`, `PrintT`, `CSVWrite` and `CSVWriteRecord` write it, which
    /// deep-normalize it first (`Print` a copy of it), so every record lists its fields in
    /// TLC's order of their names
    pub fn normalized_string(&self, v: &CV) -> String {
        // a value held normalized has no record whose order is unknown
        self.printer(|p| to_tlc_string_in(v, Some(p), HeldFields::NORMALIZED))
            .0
    }

    /// `v`, held as `held`, as TLC's `ToString` writes it, which does not normalize it: in
    /// TLC's order, but each record not normalized in the order it was built
    pub fn held_string(&self, v: &CV, held: &HeldFields) -> R<String> {
        self.printed(|p| to_tlc_string_in(v, Some(p), held))
    }

    /// `f` with the order TLC prints values in (`Printer`), and the fields of a record it
    /// printed whose order TLC may hold either way, if any
    fn printer<T>(&self, f: impl FnOnce(&Printer) -> T) -> (T, Option<Vec<String>>) {
        let p = Printer {
            order: &self.order,
            java: &self.java_records,
            unsorted: &self.unsorted,
            unknown: RefCell::new(None),
        };
        let out = f(&p);
        (out, p.unknown.into_inner())
    }

    /// `f` with the order TLC prints values in (`Printer`), or why that order is not known
    fn printed<T>(&self, f: impl FnOnce(&Printer) -> T) -> R<T> {
        match self.printer(f) {
            (_, Some(names)) => Err(format!(
                "a value holding a record with the fields {names:?}, which TLC may hold in the order it was built or sorted by name, as the spec builds one with those fields out of TLC's order of names: the generator cannot tell which TLC prints"
            ).into()),
            (out, None) => Ok(out),
        }
    }

    /// Notes a record built with its fields in the order `names`, which TLC holds in that
    /// order until it normalizes it (`HeldFields`), where that is not TLC's order of names
    pub fn note_built(&mut self, names: &[&str]) {
        let sorted = names
            .windows(2)
            .all(|w| self.order.cmp_names(w[0], w[1]) == std::cmp::Ordering::Less);
        if !sorted {
            self.note_unsorted_record(names.iter().copied());
        }
    }

    /// Notes the function `f @@ g` with keys `both`, `f`'s keys `f` and then `g`'s new ones,
    /// each `f` and `g` in TLC's order of names, as TLC holds it unnormalized
    /// (`TLC.CombineFcn`), where that order or the order TLC holds `f` or `g` in, as one
    /// such function itself, may not be TLC's order of names
    pub fn note_combined(&mut self, f: &[String], g: &[String], both: &[String]) {
        let key = |ns: &[String]| {
            let mut k = ns.to_vec();
            k.sort();
            k
        };
        let held_unsorted = self.unsorted.contains(&key(f)) || self.unsorted.contains(&key(g));
        let names: Vec<&str> = both.iter().map(String::as_str).collect();
        if held_unsorted
            || !names
                .windows(2)
                .all(|w| self.order.cmp_names(w[0], w[1]).is_lt())
        {
            self.note_unsorted(names);
        }
    }

    /// Unlike a function converted by toRcd, a record can keep its construction order
    fn note_unsorted_record<'n>(&mut self, names: impl IntoIterator<Item = &'n str>) {
        let mut key: Vec<_> = names.into_iter().map(String::from).collect();
        if key.len() > 1 {
            key.sort();
            self.unsorted_records.insert(key.clone());
            self.unsorted.insert(key);
        }
    }

    /// Notes a function whose keys TLC may hold out of name order
    pub fn note_unsorted<'n>(&mut self, names: impl IntoIterator<Item = &'n str>) {
        let mut key: Vec<String> = names.into_iter().map(String::from).collect();
        if key.len() < 2 {
            return;
        }
        key.sort();
        self.unsorted.insert(key);
    }

    /// Notes each record in `v` with two or more fields, which a Java built in an order
    /// the generator does not keep
    fn note_unsorted_in(&mut self, v: &CV) {
        match v {
            CV::Rec(fs) | CV::ReplayRecord(fs) => {
                self.note_unsorted_record(fs.iter().map(|(n, _)| n.as_str()));
                fs.iter().for_each(|(_, x)| self.note_unsorted_in(x));
            }
            CV::Tup(xs) | CV::Set(xs) => xs.iter().for_each(|x| self.note_unsorted_in(x)),
            CV::Fun(kv) => kv.iter().for_each(|(k, x)| {
                self.note_unsorted_in(k);
                self.note_unsorted_in(x);
            }),
            _ => {}
        }
    }

    /// The string the Json module's `write` makes of `v`, held as `held`, in the order TLC
    /// lists values, interned as TLC interns each string value it makes (see `ToString`)
    fn json(&self, v: &CV, held: &HeldFields, write: JsonWriter) -> R<CV> {
        let s = self.printed(|p| write(v, Some(p), held))??.0;
        Ok(self.order.string(s))
    }

    /// Pure version of [`Builtins::json`] for read-only/probe contexts: refuses if formatting
    /// would intern a brand-new startup string into `self.order`.
    fn json_pure(&self, v: &CV, held: &HeldFields, write: JsonWriter) -> R<CV> {
        let s = self.printed(|p| write(v, Some(p), held))??.0;
        self.pure_string(s)
    }

    /// A pure probe must not create or skip a rank needed by a later comparison
    fn pure_string(&self, s: String) -> R<CV> {
        if matches!(
            self.made_at(),
            Some(crate::cv::MadeAt::Startup | crate::cv::MadeAt::Trace)
        ) && self.order.rank(&s).is_none()
        {
            return Err(crate::cv::Fault::EffectRequired);
        }
        Ok(self.order.string(s))
    }

    /// Starts a frame of `kind` evaluating `name`; every `enter` is matched by a `leave`.
    /// Each frame draws from its own stream, seeded by the seed and `name`, so what a
    /// definition draws does not depend on which definition the generator evaluates first
    pub fn enter(&mut self, kind: FrameKind, name: &str) {
        let outer_rng = self.rng;
        let mut h = self.config.seed.stream() ^ 0xcbf2_9ce4_8422_2325;
        for b in name.bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0100_0000_01b3);
        }
        self.rng = h;
        self.frames.push(Frame {
            kind,
            name: name.to_string(),
            outer_rng,
            drawn: None,
            prints: Vec::new(),
            writes: Vec::new(),
            volatile: false,
            via: None,
            startup_fails: false,
        });
    }

    /// Ends the innermost frame. `constant` says whether its value is a constant that holds
    /// for the whole model; `name` names it for errors and notes. A frame that is not
    /// constant but drew a value TLC computes at each evaluation is refused, as TLC would
    /// draw again for each state
    pub fn leave(&mut self, constant: bool, name: &str) -> R<Leave> {
        let mut f = self.frames.pop().expect("leave without enter");
        // TLC computed the definition at startup, where its named writes went nowhere, and
        // each use reads the value it computed then
        if f.kind == FrameKind::Def && !f.startup_fails {
            f.writes.clear();
        }
        self.rng = f.outer_rng;
        let settled = f.kind != FrameKind::Def || (constant && !f.volatile);
        // a constant frame that only read a count, inside an ASSUME, settles with the ASSUME
        if let Some(op) = f.drawn
            && !settled
            && (!constant || self.frames.is_empty())
        {
            // the frame is evaluated again for each state, where TLC draws again
            return Err(per_state(
                op,
                &format!(
                    "a new value each time TLC evaluates {name}, whose value depends on the state"
                ),
            )
            .into());
        }
        if let Some(op) = f.drawn
            && settled
            && f.kind == FrameKind::Def
        {
            self.drawn.insert(name.to_string(), op);
        }
        if let Some(op) = f.via
            && settled
            && f.kind == FrameKind::Def
        {
            self.via.insert(name.to_string(), op);
        }
        match self.frames.last_mut() {
            // an enclosing frame settles or drops these with its own value
            Some(up) if !settled => {
                up.volatile |= f.volatile;
                up.drawn = up.drawn.or(f.drawn);
                up.via = up.via.or(f.via);
                up.prints.extend(f.prints);
                up.writes.extend(f.writes);
            }
            Some(up) => {
                up.volatile |= f.volatile;
                // a settled definition's draw is a value drawn once that the enclosing frame
                // reads
                up.via = up
                    .via
                    .or(f.via)
                    .or(f.drawn.filter(|_| f.kind == FrameKind::Def));
                up.prints.extend(f.prints);
                up.writes.extend(f.writes);
            }
            None if settled => {
                if !f.prints.is_empty() {
                    self.effect(Effect::Prints);
                }
                self.io.printed.extend(f.prints);
                self.registers.extend(f.writes);
            }
            None => {
                if !f.prints.is_empty() {
                    self.note(format!(
                        "Print in {name} not shown: TLC prints it each time it evaluates {name}, for each state"
                    ));
                }
            }
        }
        Ok(if self.startup && f.startup_fails {
            Leave::Retry
        } else if constant && !f.volatile {
            Leave::Memoize
        } else {
            Leave::Uncached
        })
    }

    /// TLC's numbered registers as the ASSUMEs left them, which the search starts from
    pub fn int_registers(&self) -> Vec<(i64, CV)> {
        self.registers
            .iter()
            .filter_map(|(k, v)| match k {
                CV::Int(i) => Some((*i, v.clone())),
                _ => None,
            })
            .collect()
    }

    /// The named register `k` as the ASSUMEs left it, if they set it
    pub fn named_register(&self, k: &str) -> Option<CV> {
        self.registers.get(&self.order.string(k.into())).cloned()
    }

    /// Whether an ASSUME encloses the current evaluation, which TLC evaluates with constant
    /// control
    pub fn in_assume(&self) -> bool {
        self.frames.iter().any(|f| f.kind == FrameKind::Assume)
    }

    fn in_frame(&self) -> bool {
        !self.frames.is_empty()
    }

    /// Whether the current evaluation is one TLC performs once, in order, before its search:
    /// an ASSUME, a constant definition or a POSTCONDITION, so a string it makes is interned
    /// when TLC interns it
    pub fn evaluates_once(&self) -> bool {
        self.in_frame() || self.startup
    }

    /// When TLC makes, and interns, a string the current evaluation makes, if it is one TLC
    /// performs once (`evaluates_once`)
    pub fn made_at(&self) -> Option<crate::cv::MadeAt> {
        use crate::cv::MadeAt;
        match self.trace.as_ref().map(|b| b.purpose) {
            Some(TracePurpose::Alias {
                known_order: true, ..
            }) => Some(MadeAt::Trace),
            Some(_) => Some(MadeAt::AfterSearch),
            None if self.in_post() => Some(MadeAt::AfterSearch),
            None => self.evaluates_once().then_some(MadeAt::Startup),
        }
    }

    /// Whether a POSTCONDITION encloses the current evaluation
    pub fn in_post(&self) -> bool {
        self.frames
            .iter()
            .any(|f| f.kind == FrameKind::Postcondition)
    }

    /// Sets the finished run the POSTCONDITIONs read
    pub fn set_finished(&mut self, run: Finished) {
        // TLC's Java builds CounterExample as [action |-> ..., state |-> ...], and each
        // action's record and location with their fields by name
        let ce = run.counter_example.clone();
        if let Ok(CV::Set(steps)) = ce.field("action") {
            for step in steps {
                if let CV::Tup(t) = &step
                    && let [_, action, _] = t.as_slice()
                {
                    for r in [Ok(action.clone()), action.field("location")] {
                        if let Ok(r) = r
                            && let CV::Rec(fs) = &r
                        {
                            let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                            self.java_record(r.clone(), &names);
                        }
                    }
                }
            }
        }
        self.java_record(ce, &["action", "state"]);
        // the search supersedes the numeric registers from replaying ASSUMEs
        // only subsequent POSTCONDITION writes may shadow its final values
        self.registers.retain(|k, _| !matches!(k, CV::Int(_)));
        self.finished = Some(run);
    }

    /// Sets what `Trace` is, or leaves it unknown
    pub fn set_trace(&mut self, trace: Option<Behavior>) {
        self.trace = trace;
    }

    /// The first read or process the startup replay found no record of, taken
    pub fn take_missed(&mut self) -> Option<String> {
        self.missed.take()
    }

    /// Records a line printed before Init stopped with an error, so the generation session keeps it
    pub fn record_print(&mut self, line: String) {
        self.effect(Effect::Prints);
        self.io.record_line(line);
    }

    /// Notes that a startup replay met `what`, which the record does not hold, and gives
    /// the error the evaluation stops with
    fn miss(&mut self, what: String) -> String {
        let m = format!(
            "replaying the check's startup met {what}, which its --io-replay record does not hold, so the evaluation cannot reproduce what TLC computed once"
        );
        self.missed.get_or_insert_with(|| m.clone());
        m
    }

    /// The time `JavaTime` reads in the innermost frame: the record's, a value an earlier
    /// round read, or the clock now, kept in this round's record
    fn java_time(&mut self) -> R<i64> {
        let frame = self
            .frames
            .last()
            .map(|f| f.name.clone())
            .unwrap_or_default();
        let n = {
            let n = self.time_reads.entry(frame.clone()).or_default();
            *n += 1;
            *n
        };
        let key = format!("{frame}#{n}");
        let known = if self.mode.after_startup() {
            None
        } else {
            self.replay
                .as_ref()
                .and_then(|r| r.times.get(&key).copied())
                .or_else(|| self.disk.borrow().times.get(&key).copied())
        };
        let secs = match known {
            Some(t) => t,
            None if self.mode == Replay::Startup => {
                return Err(self.miss(format!("JavaTime in {frame}")).into());
            }
            None => {
                let now = if let Some(post) = &mut self.post {
                    effect_io::now(post.authorize_clock())
                } else {
                    GENERATION.with_borrow_mut(|run| match run {
                        Generation::Live(gate, start) => effect_io::now(
                            start
                                .authorize_recorded_clock(gate)
                                .expect("generator owns startup"),
                        ),
                        Generation::Private(ledger) => {
                            effect_io::now(ledger.authorize_recorded_clock())
                        }
                    })
                };
                let secs = now
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_secs())
                    .unwrap_or(0);
                // TLC keeps the low 31 bits of a 32-bit int
                let t = (secs as u32 & 0x7fff_ffff) as i64;
                if !self.mode.after_startup() {
                    self.disk.borrow_mut().times.insert(key.clone(), t);
                }
                t
            }
        };
        self.io.times.insert(key, secs);
        Ok(secs)
    }

    /// Whether TLC has yet to create the checker that owns registers and the queue
    pub fn before_checker(&self) -> bool {
        self.startup || self.splitting_actions()
    }

    fn splitting_actions(&self) -> bool {
        self.frames
            .first()
            .is_some_and(|f| f.kind == FrameKind::ActionSplit)
    }

    /// Marks evaluation of definitions before the ASSUMEs
    pub fn set_startup(&mut self, on: bool) {
        self.startup = on;
    }

    fn record_mode(&self) -> RecordMode<'_> {
        match self.mode {
            Replay::Live if self.made_at() == Some(crate::cv::MadeAt::Startup) => {
                RecordMode::Startup(&self.record_stop, &self.order)
            }
            Replay::Live => RecordMode::Compile,
            Replay::Startup | Replay::AfterCheck(_) => RecordMode::Replay,
        }
    }

    /// Marks the evaluation of a definition the cfg substitutes for a constant, which TLC
    /// computes while it reads the spec, before its checker exists
    pub fn set_substituting(&mut self, on: bool) {
        self.substituting = on;
    }

    /// The checker owns effects only during ordered startup and finalization
    fn evaluation_phase(&self) -> EvaluationPhase {
        if self.in_post() {
            EvaluationPhase::Once
        } else if self.mode == Replay::AfterCheck(ReplayPurpose::Evaluate) {
            EvaluationPhase::Replay
        } else if self.before_checker() || self.in_assume() {
            EvaluationPhase::Once
        } else {
            EvaluationPhase::Search
        }
    }

    /// Whether a request to stop the checker needs an ordered runtime check
    pub(crate) fn traps_exit(&self) -> bool {
        self.evaluation_phase() != EvaluationPhase::Once
    }

    /// Trace rendering can repeat only a full file replacement, checked by serialize
    pub(crate) fn java_effect(&self, id: JavaOverride) -> R<()> {
        let context = if id == JavaOverride::Serialize && self.ordered_alias() {
            EvaluationPhase::Once
        } else {
            self.evaluation_phase()
        };
        let op = id.operator();
        if !op.effect.requires_permission() || context == EvaluationPhase::Once {
            return Ok(());
        }
        if context == EvaluationPhase::Replay {
            self.meta.withheld();
            return Err(format!("{} during trace evaluation", op.name).into());
        }
        if id.changes_files() && op.effect == OverrideEffect::Write {
            if id.runtime_writer() {
                return Err(format!("{} requires ordered interpreter evaluation", op.name).into());
            }
            return Err(format!("{} is unsupported during search", op.name).into());
        }
        Ok(())
    }

    fn skipped_effect(&self) {
        if self.evaluation_phase() == EvaluationPhase::Replay {
            self.meta.withheld();
        }
    }

    /// Whether this call prints a real trace step rather than checking an alias at startup
    pub fn ordered_alias(&self) -> bool {
        matches!(
            self.trace.as_ref().map(|b| b.purpose),
            Some(TracePurpose::Alias { ordered: true, .. })
        )
    }

    /// Whether a builtin failed the way TLC's Java fails since the last call, which makes an
    /// ASSUME false rather than unchecked
    pub fn take_failed(&mut self) -> bool {
        std::mem::replace(&mut self.failed, false)
    }

    /// `m`, recorded as a failure of TLC's evaluation when it is one
    pub fn fail(&mut self, m: crate::cv::Fault) -> crate::cv::Fault {
        if m.is_tlc_error() {
            self.failed = true;
        }
        m
    }

    /// Refuses constant `c`, which the cfg substitutes by definition `def`, when `def` drew
    /// its value outside an ASSUME: TLC evaluates a substituted definition at each use and
    /// draws again, though it computes `def` itself once
    pub fn substituted(&self, c: &str, def: &str) -> R<()> {
        match self.drawn.get(def) {
            Some(op) if !self.in_assume() => Err(per_state(
                op,
                &format!(
                    "a new value each time TLC evaluates {c}, which the cfg substitutes by {def}"
                ),
            )
            .into()),
            _ => Ok(()),
        }
    }

    /// Marks the innermost frame as holding a value TLC computes anew at each evaluation
    fn mark_drawn(&mut self, op: &'static str) {
        self.uncached += 1;
        if let Some(f) = self.frames.last_mut() {
            f.drawn = f.drawn.or(Some(op));
        }
    }

    /// Sets whether definitions are evaluated again instead of read from their values,
    /// returning what it was
    pub fn redraw(&mut self, on: bool) -> bool {
        std::mem::replace(&mut self.redrawing, on)
    }

    /// Whether definitions are evaluated again instead of read from their values
    pub fn redrawing(&self) -> bool {
        self.redrawing
    }

    /// A dependency read before its startup slot owns its draws but cannot keep them
    pub fn enter_definition(&mut self, def: &str, pending: bool) -> String {
        let frame = if pending {
            let k = self.fresh;
            self.fresh += 1;
            format!("{def} #{k}")
        } else {
            def.to_string()
        };
        self.enter(FrameKind::Def, &frame);
        frame
    }

    /// Whether `def`'s value read a value another definition drew, so it changes when that
    /// definition draws again
    pub fn draws_via(&self, def: &str) -> bool {
        self.via.contains_key(def)
    }

    /// Notes that the innermost frame read the memoized value of `def`, which may have come
    /// from a draw
    pub fn read_def(&mut self, def: &str) {
        let op = self.drawn.get(def).copied().or(self.via.get(def).copied());
        if let Some(op) = op
            && let Some(f) = self.frames.last_mut()
        {
            f.via = f.via.or(Some(op));
        }
    }

    /// A count that changes whenever an evaluation reads or sets a register or draws, so a
    /// cache of a value computed while it changed would hand out a stale register or a draw
    /// TLC makes again
    pub fn uncached(&self) -> u64 {
        self.uncached
    }

    /// Whether `def` drew its value, so TLC draws again wherever it evaluates it anew
    pub fn drew(&self, def: &str) -> bool {
        self.drawn.contains_key(def)
    }

    /// The name of a fresh evaluation of `def`, substituted for `c`, whose draws come from a
    /// stream no other evaluation uses
    pub fn fresh_name(&mut self, c: &str, def: &str) -> String {
        let k = self.fresh;
        self.fresh = k + 1;
        format!("{c} <- {def} #{k}")
    }

    fn note(&mut self, n: String) {
        if !self.notes.contains(&n) {
            self.notes.push(n);
        }
    }

    /// Evaluates from here on over `seen`, an earlier run's record, else the one this
    /// evaluation replays, performing nothing, as a replay of what that run already did;
    /// gives back what [`Builtins::replayed`] restores. TLC read the clock and ran each
    /// process once, before its search, so a read or process the record lacks stops the
    /// replay ([`Builtins::take_missed`])
    pub fn replaying(&mut self, seen: Option<Record>) -> (Option<Record>, Effects) {
        self.runs.clear();
        self.last_run = None;
        self.time_reads.clear();
        self.missed = None;
        self.mode = Replay::Startup;
        // a request that carries no record replays the evaluation's own (`--io-replay`)
        let seen = seen.or_else(|| self.replay.clone());
        let replay = std::mem::replace(&mut self.replay, seen);
        (
            replay,
            std::mem::replace(&mut self.effects, Effects::Withhold),
        )
    }

    /// Ends [`Builtins::replaying`], restoring the record and effects it gave back. What is
    /// evaluated after the replay reads the disk as the run left it, and runs its processes
    /// again, as TLC does, rather than what the replayed run saw
    pub fn replayed(
        &mut self,
        (replay, effects): (Option<Record>, Effects),
        purpose: ReplayPurpose,
    ) {
        self.runs.clear();
        self.last_run = None;
        self.time_reads.clear();
        self.disk = Rc::default();
        self.replay = replay;
        self.effects = effects;
        self.mode = Replay::AfterCheck(purpose);
        self.startup_writes = self.io.writes.len();
    }

    /// What the constants printed, wrote and read so far, emptied
    pub fn take_io(&mut self) -> Io {
        self.replace_io(Io::default())
    }

    /// Puts `io` in place of what has been printed and written, and gives that back
    pub fn replace_io(&mut self, io: Io) -> Io {
        let mut previous = std::mem::replace(&mut self.io, io);
        previous.flushed = self.disk.borrow().flushed.clone();
        previous
    }

    fn effect(&mut self, e: Effect) {
        self.uncached += 1;
        if !matches!(e, Effect::Reads(_)) || !self.io.effects.contains(&e) {
            self.io.effects.push(e);
        }
    }

    /// Notes for the model's header, emptied
    pub fn take_notes(&mut self) -> Vec<String> {
        std::mem::take(&mut self.notes)
    }

    fn next_u64(&mut self) -> u64 {
        // SplitMix64, as the simulator's walks use
        let s = self.rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
        self.rng = s;
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        let threshold = n.wrapping_neg() % n;
        loop {
            let r = self.next_u64();
            if r >= threshold {
                return r % n;
            }
        }
    }

    /// Records a print: kept with its frame, or noted as not shown outside every frame
    fn print(&mut self, line: String, op: &str) {
        self.uncached += 1;
        match self.frames.last_mut() {
            Some(f) => GENERATION.with_borrow_mut(|run| run.print(&mut f.prints, line)),
            None => self.note(format!(
                "{op} evaluated for each state is not printed: the generator prints only what the ASSUMEs and constant definitions print"
            )),
        }
    }

    /// TLC's `-dumpTrace`, a POSTCONDITION of its own: writes `text` to `path`, creating the
    /// directories it names when `mkdirs`, and prints that it wrote the file it names
    /// `shown`. `Ok(Err(why))` when Java cannot open the file, with its reason, where TLC's
    /// POSTCONDITION fails and nothing is written
    pub fn dump_trace(
        &mut self,
        path: &str,
        shown: &str,
        text: &str,
        mkdirs: bool,
    ) -> R<Result<(), Unwritable>> {
        const OP: &str = "-dumpTrace";
        if let Some(why) = self.unwritable(path, mkdirs, OP)? {
            return Ok(Err(why));
        }
        let name = format!("{OP} {shown}");
        self.enter(FrameKind::Postcondition, &name);
        let written = self.write_file(path, text.as_bytes(), false, mkdirs, OP);
        if written.is_ok() {
            let line = self
                .order
                .string(format!("CounterExample written: {shown}"));
            let s = self.normalized_string(&line);
            self.print(s, OP);
        }
        self.leave(true, &name)?;
        written.map(Ok)
    }

    /// Why Java cannot open file `path` to write, once the directories it makes when
    /// `mkdirs` are made, as the disk and this round's writes leave them: a file where a
    /// directory must be, a directory where the file is, or for one it does not make, no
    /// directory
    fn unwritable(&mut self, path: &str, mkdirs: bool, op: &str) -> R<Option<Unwritable>> {
        let p = self.path(path, op)?;
        // what a directory the path names is, once this round's earlier writes are made
        #[derive(PartialEq)]
        enum At {
            Dir,
            Nothing,
            File,
        }
        let at = |this: &mut Self, a: &Path| -> R<At> {
            Ok(match this.view(a)? {
                FileWas::Dir => At::Dir,
                FileWas::Missing => At::Nothing,
                FileWas::Bytes(_) | FileWas::Unreadable(_) => At::File,
            })
        };
        let ancestors: Vec<PathBuf> = p
            .ancestors()
            .skip(1)
            .filter(|a| !a.as_os_str().is_empty())
            .map(Path::to_path_buf)
            .collect();
        let parent = ancestors.first().cloned();
        for a in &ancestors {
            match at(self, a)? {
                At::Dir => break,
                At::Nothing => {}
                At::File => return Ok(Some(Unwritable::FileOnPath)),
            }
        }
        if !mkdirs
            && let Some(d) = parent
            && at(self, &d)? == At::Nothing
        {
            return Ok(Some(Unwritable::MissingParent));
        }
        Ok((self.view(&p)? == FileWas::Dir).then_some(Unwritable::DirAtPath))
    }

    /// `PrintT(v)`, TRUE, printing `v` as TLC's deep-normalized copy of it
    pub fn print_t(&mut self, v: &CV) -> CV {
        let s = self.normalized_string(v);
        self.print(s, "PrintT");
        CV::Bool(true)
    }

    /// `Print(out, v)`, which is `v`, printing each as TLC's deep-normalized copy of it
    pub fn print2(&mut self, out: &CV, v: &CV) -> CV {
        let line = format!(
            "{}  {}",
            self.normalized_string(out),
            self.normalized_string(v)
        );
        self.print(line, "Print");
        v.clone()
    }

    /// Notes that a print outside every frame, whose value is known only for each state, is
    /// not shown
    pub fn print_skipped(&mut self, op: &str) {
        self.skipped_effect();
        self.uncached += 1;
        self.skipped_prints += 1;
        if !self.in_frame() {
            self.note(format!(
                "{op} evaluated for each state is not printed: the generator prints only what the ASSUMEs and constant definitions print"
            ));
        }
    }

    /// How many prints have been evaluated where nothing is printed
    pub fn skipped_prints(&self) -> u64 {
        self.skipped_prints
    }

    /// Whether `PrintT` and `Print` should evaluate and print their argument here
    pub fn prints_here(&self) -> bool {
        self.in_frame()
    }

    /// A TLC module operator `op` applied to constant `args`, or `None` when `op` is not one
    /// this evaluates (or takes other arguments)
    pub fn tlc(&mut self, op: &str, args: &[CV], held: &[HeldFields]) -> Option<R<CV>> {
        self.tlc_op(op, args, held)
            .map(|r| r.map_err(|m| self.fail(m)))
    }

    /// Pure subset of [`Builtins::tlc`] callable through [`PureBuiltins`]: refuses any
    /// effectful or stateful operator (`TLCSet`, `RandomElement`, register-reading `TLCGet`,
    /// or `ToString` interning a brand-new startup string) with [`crate::cv::Fault::EffectRequired`].
    pub fn tlc_pure(&self, op: &str, args: &[CV], held: &[HeldFields]) -> Option<R<CV>> {
        let held = |i: usize| held.get(i).unwrap_or(HeldFields::UNKNOWN);
        Some(match (op, args) {
            ("ToString", [v]) => self.tlc_string_strict(v, held(0)).and_then(|s| {
                if matches!(
                    self.made_at(),
                    Some(crate::cv::MadeAt::Startup | crate::cv::MadeAt::Trace)
                ) && self.order.rank(&s).is_none()
                {
                    return Err(crate::cv::Fault::EffectRequired);
                }
                Ok(self.order.string(s))
            }),
            ("TLCEval", [v]) => self
                .within_listing_bound(v, "TLCEval", false)
                .map(|()| v.clone()),
            ("Permutations", [s]) => permutations(s, &self.order),
            ("TLCGet", [CV::Str(s)]) if s == "config" && self.get_phase() != GetPhase::Parse => {
                self.config()
            }
            ("TLCGet", [CV::Str(s)]) if s.starts_with("-D") => self.jvm_get(s),
            ("TLCGet", [CV::Str(s)]) if s == "action" && self.in_assume() => {
                Ok(unnamed_action(&self.order))
            }
            // a key TLC refuses reads nothing the checker keeps, so it raises here as it does
            // in every phase
            ("TLCGet", [k]) if GetKey::of(k) == GetKey::Invalid => Err(invalid_get_key(k)),
            ("RandomElement", [_]) if !self.in_frame() => Err(per_state(
                "RandomElement",
                "a new value each time TLC evaluates it, for each state",
            )
            .into()),
            ("TLCSet", [_, _]) if !self.in_assume() && !self.in_post() => Err(per_state(
                "TLCSet",
                "a register TLC writes for each worker as it explores",
            )
            .into()),
            ("RandomElement", [_]) | ("TLCGet", [_]) | ("TLCSet", [_, _]) => {
                Err(crate::cv::Fault::EffectRequired)
            }
            _ => return None,
        })
    }

    fn tlc_op(&mut self, op: &str, args: &[CV], held: &[HeldFields]) -> Option<R<CV>> {
        let held = |i: usize| held.get(i).unwrap_or(HeldFields::UNKNOWN);
        Some(match (op, args) {
            ("ToString", [v]) => self.tlc_string_strict(v, held(0)).and_then(|s| {
                if let Some(at) = self.made_at() {
                    self.order.intern(&s, at)?;
                }
                Ok(self.order.string(s))
            }),
            ("TLCEval", [v]) => self
                .within_listing_bound(v, "TLCEval", false)
                .map(|()| v.clone()),
            ("Permutations", [s]) => permutations(s, &self.order),
            ("RandomElement", [s]) => self.random_element(s),
            ("TLCGet", [k]) => self.tlc_get(k),
            ("TLCSet", [k, v]) => self.tlc_set(k, v),
            _ => return None,
        })
    }

    /// Pure zero-arity TLC operator `name`, or `None` (refuses `JavaTime` with
    /// [`crate::cv::Fault::EffectRequired`]).
    pub fn tlc_name_pure(&self, name: &str) -> Option<R<CV>> {
        match name {
            "Any" => Some(Ok(self.order.tracker.describe(Sym::Any))),
            "JavaTime" if !self.in_frame() => Some(Err(per_state(
                "JavaTime",
                "the wall-clock time TLC reads for each state",
            )
            .into())),
            "JavaTime" => Some(Err(crate::cv::Fault::EffectRequired)),
            _ => None,
        }
    }

    /// The value of zero-arity TLC operator `name`, or `None`
    pub fn tlc_name(&mut self, name: &str) -> Option<R<CV>> {
        match name {
            "Any" => Some(Ok(self.order.tracker.describe(Sym::Any))),
            "JavaTime" => Some(if self.in_frame() {
                // a cached generation would freeze the time TLC reads on every run, and a
                // definition whose value depends on the state reads it again for each state
                self.effect(Effect::Reads("the time (JavaTime)".into()));
                self.mark_drawn("JavaTime");
                self.java_time().map(CV::Int)
            } else {
                Err(per_state("JavaTime", "the wall-clock time TLC reads for each state").into())
            }),
            _ => None,
        }
    }

    /// Notes that evaluating effect `op` for a state stops the run, as the caller raises a
    /// check there
    pub fn trap(&mut self, op: &str) {
        self.skipped_effect();
        self.note(format!(
            "If the search reaches {op} for a state, it stops without a verdict because it cannot reproduce that effect."
        ));
    }

    /// The error for TLC module operator `op` applied to a value known only at run time
    pub fn runtime_refusal(op: &str) -> Option<String> {
        TLC_OPS.contains(&op).then(|| {
            per_state(
                op,
                "a value known only for each state, which TLC computes in Java as it explores",
            )
        })
    }

    fn draw_mismatch(&mut self, reason: String) -> String {
        let message = format!("startup draw replay failed: {reason}");
        self.enumerable = DrawStream::Mismatch(message.clone());
        message
    }

    fn replay_draw(&mut self, call: DrawCall<&CV>) -> R<Option<CV>> {
        let draws = match &mut self.enumerable {
            DrawStream::Replay(draws) => draws,
            DrawStream::Ready(_) => return Ok(None),
            DrawStream::Lost(reason) | DrawStream::Mismatch(reason) => {
                return Err(reason.clone().into());
            }
        };
        let op = call.name();
        let Some(draw) = draws.front() else {
            return Err(self
                .draw_mismatch(format!("an exhausted random draw stream at {op}"))
                .into());
        };
        let expected = draw.call.name();
        if expected != op {
            return Err(self
                .draw_mismatch(format!("a call to {op} instead of the recorded {expected}"))
                .into());
        }
        let interner = Interner::default();
        let budget = Budget::OUTSIDE_EVAL;
        let identity = call.try_map(|v| Input::new(&v.to_value(&interner, budget)?, budget));
        match identity {
            Ok(inputs) if draw.call == inputs => {
                let draw = draws.pop_front().expect("matched the front draw");
                self.mark_drawn(op);
                Ok(Some(draw.result))
            }
            Ok(_) => Err(self
                .draw_mismatch(format!("different input arguments for {op}"))
                .into()),
            Err(e) => Err(self
                .draw_mismatch(format!("an unidentified input for {op} ({e})"))
                .into()),
        }
    }

    fn random_element(&mut self, s: &CV) -> R<CV> {
        if !self.in_frame() {
            return Err(per_state(
                "RandomElement",
                "a new value each time TLC evaluates it, for each state",
            )
            .into());
        }
        if let Some(v) = self.replay_draw(DrawCall::RandomElement(s))? {
            return Ok(v);
        }
        let v = match (self.config.seed, s) {
            (_, CV::Set(xs))
                if xs.iter().any(|x| matches!(x, CV::Int(_)))
                    && xs.iter().any(|x| matches!(x, CV::Bool(_))) =>
            {
                return self.lost_draw("RandomElement");
            }
            (Seed::Random, _) => self.draw(s)?,
            (_, CV::Set(xs))
                if !xs.is_empty() && xs.iter().all(|x| matches!(x, CV::Int(_) | CV::Bool(_))) =>
            {
                xs[self.enumerable.index(xs.len())?].clone()
            }
            (_, CV::Sym(sym))
                if let Sym::Interval(lo, hi) = **sym
                    && let Ok(size @ 1..) = i32::try_from(i128::from(hi) - i128::from(lo) + 1) =>
            {
                CV::Int(lo + self.enumerable.index(size as usize)? as i64)
            }
            (Seed::Picked(_), _) => self.draw(s)?,
            (Seed::Given(_), _) => return self.lost_draw("RandomElement"),
        };
        if matches!(self.config.seed, Seed::Random) {
            self.effect(Effect::Reads("a random seed (RandomElement)".into()));
        }
        self.mark_drawn("RandomElement");
        Ok(v)
    }

    /// A member of finite set `s` drawn the way TLC's RandomElement draws one: a function,
    /// record or tuple set by drawing each component, `SUBSET b` by each member of `b` with
    /// probability 1/2, and any other set uniformly from its members
    fn draw(&mut self, s: &CV) -> R<CV> {
        match s {
            CV::Set(xs) if xs.is_empty() => {
                Err(eval_error("RandomElement of the empty set".into()))
            }
            CV::Set(xs) => Ok(xs[self.below(xs.len() as u64) as usize].clone()),
            CV::Sym(sym) => match &**sym {
                Sym::FuncSet(d, c) => {
                    let mut kv = Vec::new();
                    for k in d.elems()? {
                        kv.push((k, self.draw(c)?));
                    }
                    Ok(CV::fun(kv))
                }
                Sym::RecSet(fs) => {
                    let mut out = Vec::new();
                    for (n, x) in fs {
                        out.push((n.clone(), self.draw(x)?));
                    }
                    self.order.try_record(out)
                }
                Sym::Product(ss) => {
                    let mut out = Vec::new();
                    for x in ss {
                        out.push(self.draw(x)?);
                    }
                    Ok(CV::Tup(out))
                }
                Sym::Subset(b) => {
                    let base = b.elems()?;
                    let mut out = Vec::new();
                    for x in base {
                        if self.next_u64() >> 63 == 1 {
                            out.push(x);
                        }
                    }
                    Ok(CV::set(&self.order.tracker, out))
                }
                Sym::Perms(b) => {
                    let mut xs = b.elems()?;
                    let domain = xs.clone();
                    // Fisher-Yates
                    for i in (1..xs.len()).rev() {
                        let j = self.below(i as u64 + 1) as usize;
                        xs.swap(i, j);
                    }
                    Ok(CV::fun(domain.into_iter().zip(xs).collect()))
                }
                Sym::Interval(lo, hi) if hi >= lo => {
                    let span: u128 = (*hi as i128 - *lo as i128 + 1) as u128;
                    if self.config.tlc_ints && span > i32::MAX as u128 {
                        return Err(eval_error(format!(
                            "Size of interval value exceeds the maximum representable size (32bits): {lo}..{hi}."
                        )));
                    }
                    let v = if span == (1u128 << 64) {
                        self.next_u64() as i64
                    } else {
                        (*lo as i128 + self.below(span as u64) as i128) as i64
                    };
                    Ok(CV::Int(v))
                }
                Sym::Interval(..) => Err(eval_error("RandomElement of the empty set".into())),
                _ => Err(eval_error(format!("RandomElement of the infinite set {s}"))),
            },
            _ => Err(eval_error(format!("RandomElement of a non-set {s}"))),
        }
    }

    /// When TLC evaluates the current `TLCGet`, which decides what each key reads; the field
    /// shortcuts take it from here too, so a read of one field never answers where the
    /// whole record would not
    fn get_phase(&self) -> GetPhase {
        if self.in_post() {
            GetPhase::Post
        } else if self.splitting_actions() || (self.substituting && !self.in_assume()) {
            GetPhase::Parse
        } else {
            GetPhase::Run
        }
    }

    fn tlc_get(&mut self, k: &CV) -> R<CV> {
        match self.get_phase() {
            GetPhase::Post => self.post_get(k),
            GetPhase::Parse => {
                // an action argument keeps its value, but a definition that read
                // the empty state must read the current state again at each use
                if self.splitting_actions()
                    && matches!(GetKey::of(k), GetKey::Name("level" | "duration" | "action"))
                {
                    self.volatile();
                }
                self.parse_time_get(k)
            }
            GetPhase::Run => self.run_get(k),
        }
    }

    /// `TLCGet(k)` in an ASSUME, a definition TLC computes before it, or a state's evaluation
    fn run_get(&mut self, k: &CV) -> R<CV> {
        match GetKey::of(k) {
            GetKey::Register(i) => {
                if !self.in_assume() {
                    return Err(per_state(
                        "TLCGet",
                        "a register TLC keeps for each worker as it explores",
                    )
                    .into());
                }
                self.volatile();
                self.fails_at_startup();
                self.register(k).ok_or_else(|| {
                    crate::cv::module_error(format!("TLCGet({i}) of a register never set"))
                })
            }
            GetKey::Name(s) => match s {
                "config" => self.config(),
                // an ALIAS evaluated on a trace's state reads that state's level, its place in
                // the behavior from its initial state, as TLC numbers the states it prints
                "level" if self.trace.is_some() && !self.in_assume() => {
                    self.volatile();
                    let n = self.trace.as_ref().map_or(0, |b| b.span.len());
                    Ok(CV::Int(n as i64))
                }
                "level" | "duration" => {
                    if !self.in_assume() {
                        return Err(per_state(
                            &format!("TLCGet(\"{s}\")"),
                            "a count of the search TLC keeps as it explores",
                        )
                        .into());
                    }
                    self.volatile();
                    Ok(CV::Int(0))
                }
                "diameter" => {
                    if !self.in_assume() {
                        return Err(per_state(
                            &format!("TLCGet(\"{s}\")"),
                            "a count of the search TLC keeps as it explores",
                        )
                        .into());
                    }
                    self.volatile();
                    // ModelChecker's ConcurrentTLCTrace.getLevel() starts at 1, DFIDModelChecker
                    // inherits AbstractChecker.getProgress() == -1, and Simulator's main thread
                    // (not a SimulationWorker) returns 0
                    Ok(CV::Int(match self.config.mode {
                        RunMode::Bfs => 1,
                        RunMode::Dfid => -1,
                        RunMode::Simulate { .. } => 0,
                    }))
                }
                "distinct" | "generated" | "queue" => {
                    if !self.in_assume() {
                        return Err(per_state(
                            &format!("TLCGet(\"{s}\")"),
                            "a count of the search TLC keeps as it explores",
                        )
                        .into());
                    }
                    self.volatile();
                    // ModelChecker starts all three at 0, DFIDModelChecker inherits
                    // AbstractChecker's -1 defaults, and Simulator has TLCGlobals.mainChecker ==
                    // null so TLCGetStringValue catches NPE and throws EvalException(2145)
                    match self.config.mode {
                        RunMode::Bfs => Ok(CV::Int(0)),
                        RunMode::Dfid => Ok(CV::Int(-1)),
                        RunMode::Simulate { .. } => {
                            Err(eval_error(format!("TLCGet({s}) was undefined.")))
                        }
                    }
                }
                _ if s.starts_with("s:") => {
                    if !self.in_assume() {
                        return Err(per_state(
                            &format!("TLCGet(\"{s}\")"),
                            "a register TLC keeps for each worker as it explores",
                        )
                        .into());
                    }
                    self.volatile();
                    self.fails_at_startup();
                    self.register(k).ok_or_else(|| {
                        crate::cv::module_error(format!("TLCGet(\"{s}\") of a register never set"))
                    })
                }
                _ if s.starts_with("-D") => self.jvm_get(s),
                "action" if self.in_assume() => Ok(unnamed_action(&self.order)),
                _ => Err(format!("TLCGet(\"{s}\") is not supported").into()),
            },
            GetKey::Invalid => Err(invalid_get_key(k)),
        }
    }

    /// `TLCGet(k)` where TLC evaluates it while it reads the spec: with no checker yet, a
    /// counter of the search, the run's config, its statistics and every register are
    /// undefined (`TLCGetSet.TLCGetEval`), while the level and the duration are not
    fn parse_time_get(&self, k: &CV) -> R<CV> {
        let undefined = |k: &str| Err(eval_error(format!("TLCGet({k}) was undefined.")));
        match GetKey::of(k) {
            GetKey::Register(i) => undefined(&i.to_string()),
            GetKey::Name(s) => match s {
                // TLCState.Empty is a level-one state, unlike a constant-control evaluation
                "level" => Ok(CV::Int(i64::from(self.splitting_actions()))),
                "duration" => Ok(CV::Int(0)),
                // the JVM's properties are set before TLC reads the spec
                _ if s.starts_with("-D") => self.jvm_get(s),
                "action" => Ok(unnamed_action(&self.order)),
                // TLC answers it before its checker exists, with its build, which warpspec
                // does not know
                "revision" => Err(format!("TLCGet(\"{s}\") is not supported").into()),
                // a counter, the run's records, a register or a key TLC does not know
                _ => undefined(s),
            },
            GetKey::Invalid => Err(invalid_get_key(k)),
        }
    }

    /// `TLCGet(k)` in a POSTCONDITION, which reads the finished run's counters
    fn post_get(&mut self, k: &CV) -> R<CV> {
        let key = GetKey::of(k);
        if matches!(key, GetKey::Register(_)) {
            self.volatile();
            if let Some(value) = self.register(k) {
                return Ok(value);
            }
        }
        let run = self
            .finished
            .as_ref()
            .ok_or("TLCGet in a POSTCONDITION evaluated with no finished run")?;
        let s = match key {
            GetKey::Name(s) => s,
            GetKey::Register(i) => match &run.regs {
                Some(regs) => match regs.get(&i) {
                    Some(Ok(v)) => return Ok(v.clone()),
                    Some(Err(why)) => {
                        return Err(format!("TLCGet({i}) in a POSTCONDITION: {why}").into());
                    }
                    None => return Err(eval_error(format!("TLCGet({i}) was undefined."))),
                },
                None => {
                    return Err(format!(
                        "TLCGet({k}) in a POSTCONDITION reads TLC's registers as the run left them, which warpspec does not keep"
                    ).into());
                }
            },
            GetKey::Invalid => return Err(invalid_get_key(k)),
        };
        match s {
            "config" => self.config(),
            // TLC evaluates a POSTCONDITION outside any state
            "level" => Ok(CV::Int(0)),
            // the named registers, each a tuple of its value on each of TLC's workers: those
            // the ASSUMEs set, which TLC sets on every worker, then `_POSSIBLE`'s, once a
            // predicate was evaluated
            "all:named" => {
                let unknown =
                    |why: &str| format!("TLCGet(\"all:named\") in a POSTCONDITION: {why}");
                if let Some(why) = &run.named_unknown {
                    return Err(unknown(why).into());
                }
                let workers = self.workers().get();
                let mut named_regs: BTreeMap<CV, CV> = self
                    .registers
                    .iter()
                    .filter(|(k, _)| matches!(k, CV::Str(s) if s.starts_with("s:")))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                // Include uncommitted writes from active frames in write order so
                // `TLCSet("s:k", v)` is immediately visible to `TLCGet("all:named")`
                // in the same POSTCONDITION (matching TLC's `AbstractChecker.setAllValues`).
                for frame in &self.frames {
                    for (k, v) in &frame.writes {
                        if matches!(k, CV::Str(s) if s.starts_with("s:")) {
                            named_regs.insert(k.clone(), v.clone());
                        }
                    }
                }
                // each worker counts the steps it takes on its own register, so which worker
                // took which step decides them; warpspec reports the schedule where the first
                // worker took every step, one TLC's workers may run, as a VIEW's states do;
                // an explicit postcondition write to `"s:_possible"` overwrites every worker
                let possible = (!named_regs
                    .contains_key(&self.order.string(POSSIBLE_REGISTER.into())))
                .then(|| run.possible_registers())
                .transpose()?
                .flatten()
                .filter(|r| r.explorer != CV::Tup(Vec::new()));
                let registers = named_regs.len() + usize::from(possible.is_some());
                // a copy of each register for each worker, which a run with TLC's largest
                // worker counts cannot hold, where TLC runs out of memory too
                let copies = u64::try_from(registers)
                    .ok()
                    .and_then(|n| n.checked_mul(u64::from(workers)))
                    .filter(|&n| n <= MAX_NAMED_COPIES);
                if copies.is_none() {
                    return Err(unknown(&format!(
                        "it holds a copy of each of the {registers} named registers for each of TLC's {workers} workers, more than the {MAX_NAMED_COPIES} copies warpspec builds"
                    )).into());
                }
                let mut named: Vec<(CV, CV)> = named_regs
                    .into_iter()
                    .map(|(k, v)| (k, CV::Tup(vec![v; workers as usize])))
                    .collect();
                if let Some(regs) = possible {
                    let mut copies = Vec::with_capacity(workers as usize);
                    copies.push(regs.explorer.clone());
                    if workers > 1 {
                        let Some(idle) = &regs.idle else {
                            return Err(unknown(&format!(
                                "no _POSSIBLE state predicate was evaluated on an initial state, so the register is unset on those of TLC's {workers} workers that took no step, which TLC's tuple holds no value for"
                            )).into());
                        };
                        copies.extend(std::iter::repeat_n(idle.clone(), workers as usize - 1));
                    }
                    named.push((self.order.string(POSSIBLE_REGISTER.into()), CV::Tup(copies)));
                }
                Ok(match named.is_empty() {
                    true => CV::Tup(Vec::new()),
                    false => CV::fun(named),
                })
            }
            "stats" => match (&run.stats, &run.missing) {
                (Some(v), _) => v.whole(&self.order),
                (None, Some(why)) => {
                    Err(format!("TLCGet(\"stats\") in a POSTCONDITION: {why}").into())
                }
                (None, None) => Err(crate::cv::module_error(format!(
                    "TLCGet({s}) was undefined."
                ))),
            },
            _ if s.starts_with("-D") => self.jvm_get(s),
            _ => match (run.counters.get(s), &run.missing) {
                (Some(v), _) => Ok(v.clone()),
                (None, Some(why)) if COUNTERS.contains(&s) => {
                    Err(format!("TLCGet(\"{s}\") in a POSTCONDITION: {why}").into())
                }
                (None, _) if COUNTERS.contains(&s) => Err(crate::cv::module_error(format!(
                    "TLCGet({s}) was undefined."
                ))),
                (None, _) => Err(format!("TLCGet(\"{s}\") is not supported").into()),
            },
        }
    }

    /// `CounterExample`, `ToTrace` and `Trace` of TLCExt, where TLC knows them
    fn tlc_ext(&mut self, op: &str, args: &[CV]) -> Option<R<CV>> {
        // elsewhere, CounterExample and Trace are refused as the other Java overrides are
        Some(match (op, args) {
            ("TLCExt!CounterExample", []) if self.in_post() => match &self.finished {
                Some(run) => Ok(run.counter_example.clone()),
                None => Err("CounterExample in a POSTCONDITION evaluated with no finished run".into()),
            },
            ("_Possible!_Counts", []) if self.in_post() => match &self.finished {
                Some(run) => run.possible_counts(),
                None => Err("_Counts in a POSTCONDITION evaluated with no finished run".into()),
            },
            ("TLCExt!ToTrace", [ce]) => to_trace(ce),
            ("TLCExt!Trace", []) => match self.trace.as_ref().map(|b| b.states[b.span.clone()].to_vec()) {
                // each state's behavior differs, so no enclosing definition is memoized
                Some(states) => {
                    self.volatile();
                    Ok(CV::Tup(states))
                }
                // TLC has no current state after the run
                None if self.in_post() => Err(eval_error(
                    "Trace in a POSTCONDITION: there is no current state, so no behavior leads to it".into(),
                )),
                None => return None,
            },
            _ => return None,
        })
    }

    /// Whether TLCGetOrDefault takes the class of its default in this evaluation
    pub(crate) fn uses_default(&self, k: &CV) -> bool {
        self.before_checker() || (self.in_assume() && self.register(k).is_none())
    }

    fn register(&self, k: &CV) -> Option<CV> {
        let pending = self
            .frames
            .iter()
            .rev()
            .flat_map(|f| f.writes.iter().rev())
            .find(|(w, _)| w == k)
            .map(|(_, v)| v.clone());
        pending.or_else(|| self.registers.get(k).cloned())
    }

    /// Marks the frames enclosing this evaluation as failing when TLC computes them at
    /// startup, which it then computes at each use instead
    fn fails_at_startup(&mut self) {
        for f in &mut self.frames {
            f.startup_fails = true;
        }
    }

    /// Marks the frames enclosing this evaluation as reading something TLC computes per
    /// evaluation, so none of them is memoized
    fn volatile(&mut self) {
        self.uncached += 1;
        for f in &mut self.frames {
            f.volatile = true;
        }
    }

    fn tlc_set(&mut self, k: &CV, v: &CV) -> R<CV> {
        let valid = matches!(k, CV::Int(i) if *i >= 0)
            || matches!(k, CV::Str(s) if s.starts_with("s:") || s == "exit" || s == "pause");
        if !valid {
            return Err(k.argument_error(format!("TLCSet of {k}")));
        }
        if matches!(k, CV::Int(_)) {
            self.fails_at_startup();
            if self.splitting_actions() {
                return Err(eval_error("TLCSet before checker creation".into()));
            }
        }
        if !self.in_assume() && !self.in_post() {
            return Err(per_state(
                "TLCSet",
                "a register TLC writes for each worker as it explores",
            )
            .into());
        }
        // TLCGetSet compares with BoolValue.ValTrue by identity. A definition
        // can have returned TRUE before checker creation or been left for
        // evaluation at use. Neither a stop nor a no-op is safe to assume
        let in_def = self.frames.iter().any(|f| f.kind == FrameKind::Def);
        if self.in_assume() && matches!(k, CV::Str(s) if s == "exit") && matches!(v, CV::Bool(true))
        {
            if in_def {
                return Err("cannot determine whether TLC evaluated TLCSet(\"exit\", TRUE) before the checker started or during the assumption".into());
            }
            return Err("TLCSet(\"exit\", TRUE) requires stopping the active checker".into());
        }
        // TLC computes each definition without parameters at startup, before a checker exists
        // to hold a named register, so the write goes nowhere and each use reads the TRUE it
        // computed then, unless that computation fails (see `leave`); an integer register's
        // write fails there, which TLC swallows, computing the definition at each use instead
        let named = matches!(k, CV::Str(s) if s.starts_with("s:"));
        // TLC computes a definition that sets a register at each use, as TLCSet is not
        // constant, unless it computed the definition at startup
        if !(named && in_def) {
            self.volatile();
        } else {
            self.uncached += 1;
        }
        // TLCSet("exit", TRUE) returns TRUE before the search and after it ends
        if matches!(k, CV::Int(_)) || named {
            self.frames
                .last_mut()
                .expect("in an ASSUME")
                .writes
                .push((k.clone(), v.clone()));
        }
        Ok(CV::Bool(true))
    }

    /// `TLCGet("config")`, refused when a field's value is not known
    fn config(&self) -> R<CV> {
        let mut fields = Vec::new();
        for (k, v) in self.config_fields() {
            fields.push((k.to_string(), v.map_err(Unknown::why)?));
        }
        self.order.try_record(fields)
    }

    /// Field `name` of `TLCGet("stats")` in a POSTCONDITION, which reads when the record's
    /// other fields are unknown; None outside one, or for a field TLC's record lacks, which
    /// the whole record's access then reports
    pub fn stats_field(&self, name: &str) -> Option<R<CV>> {
        if self.get_phase() != GetPhase::Post {
            return None;
        }
        self.finished.as_ref()?.stats.as_ref()?.field(name)
    }

    /// Resolves `TLCGet("-D...")` through [`JvmProperties`], mapping an empty key to TLC's
    /// core evaluation error and an unknown JVM/TLC property to a refusal
    fn jvm_get(&self, key: &str) -> R<CV> {
        match self.config.jvm.get_tlc(key) {
            Ok(v) => Ok(self.order.string(v)),
            Err(JvmPropertyError::EmptyKey) => {
                Err(crate::cv::eval_error("key can't be empty".into()))
            }
            Err(JvmPropertyError::Unsupported(why)) => Err(why.into()),
        }
    }

    /// `TLCGet("config").name`, read on its own, so that a field whose value is not known
    /// leaves the others readable; returns TLC's nonexistent-field evaluation error when the
    /// record has no such field. Where the whole record is undefined, as in a cfg
    /// substitution, so is each field
    pub fn config_field(&self, name: &str) -> Option<R<CV>> {
        match self.get_phase() {
            GetPhase::Parse => {
                return Some(self.parse_time_get(&self.order.string("config".into())));
            }
            GetPhase::Post | GetPhase::Run => {}
        }
        match self.config_fields().into_iter().find(|(k, _)| *k == name) {
            Some((_, v)) => Some(v.map_err(|e| e.why().into())),
            None => Some(Err(crate::cv::eval_error(format!(
                "Attempted to select nonexistent field \"{name}\" from TLCGet(\"config\")"
            )))),
        }
    }

    /// TLC's `-fp`, the index of the run's fingerprint polynomial, None where TLC picks one
    /// at random
    pub fn fingerprint_index(&self) -> Option<usize> {
        let poly = self.config.fingerprint?;
        warpspec_modules::fp64::POLYS
            .iter()
            .position(|&p| p == poly)
    }

    /// The workers the run had, which TLC keeps a copy of each register for
    pub fn workers(&self) -> Workers {
        self.config.workers
    }

    /// The fields of `TLCGet("config")` in the run's mode, each its value or why it is not
    /// known; the simulator's has no fingerprint, and the search's no trace count or depth
    fn config_fields(&self) -> Vec<(&'static str, Result<CV, Unknown>)> {
        // TLC reports its seed and polynomial as the Java longs they are
        let long = |v: i64| self.order.string(v.to_string());
        let mut f = vec![
            ("deadlock", Ok(CV::Bool(self.config.deadlock))),
            ("worker", Ok(CV::Int(i64::from(self.workers().get())))),
            (
                "seed",
                self.config
                    .seed
                    .reported()
                    .map(|s| long(s as i64))
                    .ok_or(Unknown::Seed),
            ),
            ("install", Err(Unknown::Install)),
        ];
        match self.config.mode {
            RunMode::Bfs | RunMode::Dfid => f.extend([
                ("mode", Ok(self.order.string("bfs".into()))),
                (
                    "fingerprint",
                    self.config
                        .fingerprint
                        .map(long)
                        .ok_or(Unknown::Fingerprint),
                ),
            ]),
            RunMode::Simulate { num, depth } => {
                // TLC reports `num` times the workers as a Java int, the long product cut to
                // its low 32 bits, so a run with no `num` reports -1 on one worker
                let traces = num
                    .map(|n| {
                        CV::Int(i64::from(
                            n.wrapping_mul(i64::from(self.workers().get())) as i32
                        ))
                    })
                    .ok_or(Unknown::Traces);
                f.extend([
                    ("mode", Ok(self.order.string("simulate".into()))),
                    ("traces", traces),
                    (
                        "depth",
                        Ok(CV::Int(i64::try_from(depth).unwrap_or(i64::MAX))),
                    ),
                    ("aril", Ok(long(0))),
                    ("sched", Ok(self.order.string("random".into()))),
                ])
            }
        }
        f
    }

    /// A CommunityModules operator that TLC implements in Java, by its qualified name
    /// `Module!Op`, applied to constant `args`, with the Java class of each value
    /// where known. Returns `None` for an operator the generator does not compute
    pub fn java(
        &mut self,
        op: &str,
        args: &[CV],
        classes: &[HeldClass],
        held: &[HeldFields],
    ) -> Option<R<CV>> {
        if JavaOverride::qualified(op).and_then(JavaOverride::environment_init)
            == Some(EnvironmentInit::AfterArguments)
            && let Err(err) = self.enter_io_utils()
        {
            return Some(Err(self.fail(err)));
        }
        let result = self.java_op(op, args, classes, held)?;
        Some(
            result
                .and_then(|v| {
                    if let Some(at) = self.made_at() {
                        match (JavaStrings::of(op), &v) {
                            (Some(JavaStrings::Text), CV::Str(s)) => self.order.intern(s, at)?,
                            (Some(JavaStrings::ProcessRecord), CV::Rec(_)) => {
                                // the IOUtils constructor makes stdout before stderr
                                for name in ["stdout", "stderr"] {
                                    if let CV::Str(s) = v.field(name)? {
                                        self.order.intern(&s, at)?;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    Ok(v)
                })
                .map_err(|m| self.fail(m)),
        )
    }

    /// Pure subset of [`Builtins::java`] callable through [`PureBuiltins`]: evaluates only
    /// side-effect-free Java operators and refuses I/O, process execution, RNG draws, and
    /// model-value creation with [`crate::cv::Fault::EffectRequired`].
    pub fn java_pure(
        &self,
        op: &str,
        args: &[CV],
        classes: &[HeldClass],
        held: &[HeldFields],
    ) -> Option<R<CV>> {
        let held = |i: usize| held.get(i).unwrap_or(HeldFields::UNKNOWN);
        Some(match (op, args) {
            ("SequencesExt!SetToSeq", [s]) if !matches!(s, CV::Set(_) | CV::Sym(_)) => {
                Err(eval_error(format!("SetToSeq of {s}, which is not a set")))
            }
            ("SequencesExt!SetToSeq", [s]) => s.elems().and_then(|xs| {
                if crate::stage::sort_stops(&xs, &self.order) {
                    return Err(eval_error(format!(
                        "SetToSeq of {s}, whose members TLC cannot compare"
                    )));
                }
                self.order.sort(&xs).map(CV::Tup).ok_or_else(|| {
                    format!("SetToSeq of {s}, whose members' TLC order the generator does not know")
                        .into()
                })
            }),
            ("IOUtils!atoi", [CV::Str(s)]) => s
                .parse::<i32>()
                .map(|i| CV::Int(i as i64))
                .map_err(|_| eval_error(format!("atoi of \"{s}\""))),
            ("IOUtils!atoi", [v]) => Err(eval_error(format!("atoi of a non-string {v}"))),
            ("Json!ToJson", [v]) => self.json_pure(v, held(0), json_node),
            ("Json!ToJsonArray", [v]) => {
                array_writer(v, classes.first()).and_then(|write| self.json_pure(v, held(0), write))
            }
            ("Json!ToJsonObject", [v]) => object_writer(v, classes.first())
                .and_then(|write| self.json_pure(v, held(0), write)),
            ("CBOR!ToCBOR", [v]) => cbor::encode(v, "ToCBOR").map(bytes_tuple),
            ("CBOR!FromCBOR", [v])
                if !matches!(
                    self.made_at(),
                    Some(crate::cv::MadeAt::Startup | crate::cv::MadeAt::Trace)
                ) =>
            {
                self.decode_cbor(v)
            }
            ("SVG!SVGElemToString", [e]) => svg_record("SVGElemToString", e, classes.first())
                .and_then(|()| {
                    self.svg_elem(e, held(0), true)
                        .map(|s| self.order.string(s))
                }),
            ("SVG!NodeOfRingNetwork", [cx, cy, r, n, m]) => {
                ring_node(&self.order, [cx, cy, r, n, m])
            }
            ("SVG!PointOnLine", [from, to, k]) => point_on_line(&self.order, from, to, k, classes),
            ("Statistics!ChiSquare", [e, a, CV::Str(alpha)]) => {
                chi_square(e, a, alpha, &self.order)
            }
            ("TLCExt!ToTrace", [ce]) => to_trace(ce),
            ("TLCExt!TLCFP", [v]) => self.tlc_fp(v),
            ("Randomization!RandomSubset" | "Randomization!RandomSetOfSubsets", _)
                if !self.in_frame() =>
            {
                let short = op.split_once('!').map_or(op, |(_, s)| s);
                Err(per_state(
                    short,
                    "a new value each time TLC evaluates it, for each state",
                )
                .into())
            }
            (
                "IOUtils!IOExec"
                | "IOUtils!IOEnvExec"
                | "IOUtils!IOExecTemplate"
                | "IOUtils!IOEnvExecTemplate",
                _,
            ) if !self.process_frame() => {
                let short = op.split_once('!').map_or(op, |(_, s)| s);
                Err(Self::process_refusal(short))
            }
            (
                "IOUtils!IOEnv"
                | "Json!JsonSerialize"
                | "Json!ndJsonSerialize"
                | "Json!JsonDeserialize"
                | "Json!ndJsonDeserialize"
                | "CSV!CSVWrite"
                | "CSV!CSVWriteRecord"
                | "CSV!CSVRead"
                | "CSV!CSVRecords"
                | "CBOR!FromCBOR"
                | "CBOR!CBORSerialize"
                | "CBOR!CBORDeserialize"
                | "IOUtils!IOExec"
                | "IOUtils!IOEnvExec"
                | "IOUtils!IOExecTemplate"
                | "IOUtils!IOEnvExecTemplate"
                | "IOUtils!Serialize"
                | "IOUtils!Deserialize"
                | "Randomization!RandomSubset"
                | "Randomization!RandomSetOfSubsets"
                | "TLCExt!TLCModelValue"
                | "TLCExt!TLCGetOrDefault"
                | "TLCExt!Trace"
                | "TLCExt!CounterExample"
                | "_Possible!_Counts",
                _,
            ) => Err(crate::cv::Fault::EffectRequired),
            (op, args) if JAVA_TYPED.contains(&op) => Err(eval_error(format!(
                "{op} of {}, an argument of a type TLC's Java rejects",
                args.iter()
                    .map(|a| a.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ))),
            _ => return None,
        })
    }

    fn java_op(
        &mut self,
        op: &str,
        args: &[CV],
        classes: &[HeldClass],
        held: &[HeldFields],
    ) -> Option<R<CV>> {
        let held = |i: usize| held.get(i).unwrap_or(HeldFields::UNKNOWN);
        if let Some(r) = self.java_classes(op, args, classes) {
            return Some(r);
        }
        if let Some(r) = self.tlc_ext(op, args) {
            return Some(r);
        }
        Some(match (op, args) {
            // the Java lists the set as TLC normalizes it
            ("SequencesExt!SetToSeq", [s]) if !matches!(s, CV::Set(_) | CV::Sym(_)) => {
                Err(eval_error(format!("SetToSeq of {s}, which is not a set")))
            }
            ("SequencesExt!SetToSeq", [s]) => s.elems().and_then(|xs| {
                if crate::stage::sort_stops(&xs, &self.order) {
                    return Err(eval_error(format!(
                        "SetToSeq of {s}, whose members TLC cannot compare"
                    )));
                }
                self.order.sort(&xs).map(CV::Tup).ok_or_else(|| {
                    format!("SetToSeq of {s}, whose members' TLC order the generator does not know")
                        .into()
                })
            }),
            ("IOUtils!IOEnv", []) => {
                let order = self.order.clone();
                self.env()
                    .map(|vars| {
                        vars.iter()
                            .map(|(k, v)| (order.name(k.clone()), order.string(v.clone())))
                            .collect()
                    })
                    .and_then(|fields| CV::input_record(fields, self.record_mode()))
            }
            ("IOUtils!atoi", [CV::Str(s)]) => s
                .parse::<i32>()
                .map(|i| CV::Int(i as i64))
                .map_err(|_| eval_error(format!("atoi of \"{s}\""))),
            ("IOUtils!atoi", [v]) => Err(eval_error(format!("atoi of a non-string {v}"))),
            ("Json!ToJson", [v]) => self.json(v, held(0), json_node),
            ("Json!ToJsonArray", [v]) => {
                array_writer(v, classes.first()).and_then(|write| self.json(v, held(0), write))
            }
            ("Json!ToJsonObject", [v]) => {
                object_writer(v, classes.first()).and_then(|write| self.json(v, held(0), write))
            }
            ("Json!JsonSerialize", [CV::Str(p), v]) => self.json_serialize(p, v, held(1)),
            ("Json!ndJsonSerialize", [CV::Str(p), v]) => self.nd_json_serialize(p, v, held(1)),
            ("Json!JsonDeserialize", [CV::Str(p)]) => self.json_deserialize(p),
            ("Json!ndJsonDeserialize", [CV::Str(p)]) => self.nd_json_deserialize(p),
            // the CSV writers deep-normalize their argument, so how it is held does not matter
            ("CSV!CSVWrite", [CV::Str(t), v, CV::Str(p)]) => self.csv_write(t, v, p),
            ("CSV!CSVWriteRecord", [r, CV::Str(d), CV::Bool(h), CV::Str(p)]) => {
                self.csv_write_record(r, d, *h, p)
            }
            ("CSV!CSVRead", [cols, CV::Str(d), CV::Str(p)]) => self.csv_read(cols, d, p),
            ("CSV!CSVRecords", [CV::Str(p)]) => self.csv_records(p),
            ("CBOR!ToCBOR", [v]) => cbor::encode(v, "ToCBOR").map(bytes_tuple),
            ("CBOR!FromCBOR", [v]) => self.decode_cbor(v),
            ("CBOR!CBORSerialize", [CV::Str(p), v]) => self.cbor_serialize(p, v),
            ("CBOR!CBORDeserialize", [CV::Str(p)]) => self.cbor_deserialize(p),
            ("IOUtils!IOExec", [cmd]) => self.exec("IOExec", None, cmd, None),
            ("IOUtils!IOEnvExec", [env, cmd]) => self.exec("IOEnvExec", Some(env), cmd, None),
            ("IOUtils!IOExecTemplate", [cmd, ps]) => {
                self.exec("IOExecTemplate", None, cmd, Some(ps))
            }
            ("IOUtils!IOEnvExecTemplate", [env, cmd, ps]) => {
                self.exec("IOEnvExecTemplate", Some(env), cmd, Some(ps))
            }
            ("IOUtils!Serialize", [v, dest, opts]) => {
                let result = self.serialize(v, dest, opts);
                if self.ordered_alias() && !matches!(result, Some(Ok(_))) {
                    self.meta.withheld();
                }
                result?
            }
            ("IOUtils!Deserialize", [src, opts]) => self.deserialize(src, opts)?,
            ("Randomization!RandomSubsetSet", [k, p, s]) if self.in_frame() => {
                return self
                    .replay_draw(DrawCall::RandomSubsetSet(k, p, s))
                    .transpose();
            }
            ("Randomization!RandomSubset", [k, s]) => self.random_subset(k, s),
            ("Randomization!RandomSetOfSubsets", [k, n, s]) => {
                self.random_set_of_subsets(DrawCall::RandomSetOfSubsets, k, n, s)
            }
            ("TLCExt!TLCModelValue", [CV::Str(m)]) => {
                self.made_models.insert(m.to_string());
                Ok(CV::Model(m.clone()))
            }
            ("TLCExt!TLCModelValue", [v]) => {
                Err(v.argument_error(format!("TLCModelValue of a non-string {v}")))
            }
            ("TLCExt!TLCGetOrDefault", [k, d]) => self.tlc_get_or_default(k, d),
            ("TLCExt!TLCFP", [v]) => self.tlc_fp(v),
            ("SVG!SVGElemToString", [e]) => svg_record("SVGElemToString", e, classes.first())
                .and_then(|()| {
                    self.svg_elem(e, held(0), false)
                        .map(|s| self.order.string(s))
                }),
            ("SVG!NodeOfRingNetwork", [cx, cy, r, n, m]) => {
                ring_node(&self.order, [cx, cy, r, n, m])
            }
            ("SVG!PointOnLine", [from, to, k]) => point_on_line(&self.order, from, to, k, classes),
            ("Statistics!ChiSquare", [e, a, CV::Str(alpha)]) => {
                chi_square(e, a, alpha, &self.order)
            }
            // an argument of a type the Java does not take, such as a path that is no string,
            // is TLC's evaluation error
            (op, args) if JAVA_TYPED.contains(&op) => Err(eval_error(format!(
                "{op} of {}, an argument of a type TLC's Java rejects",
                args.iter()
                    .map(|a| a.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ))),
            _ => return None,
        })
    }

    /// `TLCFP(v)` as `TLCExt.tlcFingerprint` computes it: the low 32 bits of the fingerprint
    /// of `v` deep-normalized, which lists every set and orders every set's members and every
    /// domain in TLC's order. TLC fingerprints a set, function, record or tuple by its members
    /// alone, however it holds it, so equal values have equal fingerprints. The polynomial is
    /// the one `-fp` picks or, where TLC picks one at random, the first, which a TLC run picks
    /// too, as the interpreter's `TLCFP` does
    fn tlc_fp(&self, v: &CV) -> R<CV> {
        let f = Fp64::new(self.fingerprint_index().unwrap_or(0))
            .ok_or_else(|| tlc_fp_refusal("and the run's -fp names no polynomial"))?;
        let fp = self.fp_extend(&f, f.start(), v)?;
        // FP64.Hash: the low half
        Ok(CV::Int(i64::from(fp as i32)))
    }

    /// `fp` extended by `v` as TLC's `Value.fingerPrint` extends it
    fn fp_extend(&self, f: &Fp64, fp: i64, v: &CV) -> R<i64> {
        let size = |n: usize| {
            i32::try_from(n)
                .map_err(|_| tlc_fp_refusal("and a set or domain this large has no Java int size"))
        };
        Ok(match v {
            CV::Bool(b) => f.bool_value(fp, *b),
            CV::Int(i) => f.int_value(
                fp,
                i32::try_from(*i).map_err(|_| {
                    tlc_fp_refusal(&format!("and {i} is no 32-bit integer TLC holds"))
                })?,
            ),
            CV::Str(s) => f.string_value(fp, s),
            CV::Model(m) => {
                return Err(tlc_fp_refusal(&format!(
                    "and TLC fingerprints model value {m} by the number SANY's parser gave its name, which the generator does not know"
                )).into());
            }
            CV::Set(xs) => {
                if crate::stage::sort_stops(xs, &self.order) {
                    return Err(eval_error(format!(
                        "TLCFP of {v}, whose members TLC cannot compare"
                    )));
                }
                let xs = self.order.sort(xs).ok_or_else(|| {
                    tlc_fp_refusal(&format!(
                        "and the TLC order of the members of {v}, which the fingerprint follows, is not known"
                    ))
                })?;
                let mut fp = f.set_value(fp, size(xs.len())?);
                for x in &xs {
                    fp = self.fp_extend(f, fp, x)?;
                }
                fp
            }
            CV::Tup(_) | CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_) => {
                let g = v.graph().unwrap_or_default();
                let keys: Vec<CV> = g.iter().map(|(k, _)| k.clone()).collect();
                if crate::stage::sort_stops(&keys, &self.order) {
                    return Err(eval_error(format!(
                        "TLCFP of {v}, whose domain's members TLC cannot compare"
                    )));
                }
                let g = self.order.sort_graph(g).ok_or_else(|| {
                    tlc_fp_refusal(&format!(
                        "and the TLC order of the domain of {v}, which the fingerprint follows, is not known"
                    ))
                })?;
                let mut fp = f.fcn_value(fp, size(g.len())?);
                for (k, x) in &g {
                    fp = self.fp_extend(f, fp, k)?;
                    fp = self.fp_extend(f, fp, x)?;
                }
                fp
            }
            // a finite set the generator describes rather than lists, which TLC lists to
            // fingerprint it (`convertAndCache`)
            CV::Sym(s)
                if matches!(
                    **s,
                    Sym::FuncSet(..) | Sym::RecSet(_) | Sym::Product(_) | Sym::Subset(_)
                ) =>
            {
                return self.fp_extend(f, fp, &CV::Set(v.elems()?));
            }
            // any other: an infinite set, which TLC fails to fingerprint, one TLC keeps lazy
            // and fails to list past -maxSetSize, or one too large to list here
            CV::Sym(_) => {
                return Err(tlc_fp_refusal(&format!(
                    "and the generator does not list {v}, which TLC lists, or fails to list, to fingerprint it"
                )).into());
            }
        })
    }

    /// Environment names are strings even when they cannot be printed as record fields
    pub(crate) fn env_domain(&mut self) -> R<CV> {
        self.java_effect(JavaOverride::IoEnv)?;
        let order = self.order.clone();
        let vars = self.env()?;
        for name in vars.keys() {
            order.intern(name, crate::cv::MadeAt::AfterSearch)?;
        }
        Ok(CV::set(
            &order.tracker,
            vars.keys().cloned().map(|s| order.string(s)).collect(),
        ))
    }

    /// Read one variable without constructing a record from unrelated names
    pub(crate) fn env_field(&mut self, name: &str) -> R<CV> {
        self.java_effect(JavaOverride::IoEnv)?;
        let v = self
            .env()?
            .get(name)
            .cloned()
            .ok_or_else(|| eval_error(format!("no field {name} in IOEnv")))?;
        self.order.intern(&v, crate::cv::MadeAt::AfterSearch)?;
        Ok(self.order.string(v))
    }

    /// A call made once during startup reserves the environment's string ranks
    pub(crate) fn enter_io_utils(&mut self) -> R<()> {
        if self.made_at() == Some(crate::cv::MadeAt::Startup) {
            self.startup_environment()?;
        }
        Ok(())
    }

    fn startup_environment(&mut self) -> R<&BTreeMap<String, String>> {
        self.effect(Effect::Reads("the environment (IOEnv)".into()));
        if let Some(ref vars) = self.env {
            return Ok(vars);
        }
        let Ok(entries) = warpspec_sema::order::io_environment(&self.config.env) else {
            // a projection or atoi can still run without knowing System.getenv's order
            self.order.unknown_environment();
            return Ok(self.environment_map());
        };
        for (key, value) in &entries {
            self.order.intern_environment(key)?;
            self.order.intern_environment(value)?;
        }
        Ok(self.env.insert(entries.into_iter().collect()))
    }

    fn env(&mut self) -> R<&BTreeMap<String, String>> {
        // a projection can run before the startup walk reaches IOEnv itself
        if self.made_at() == Some(crate::cv::MadeAt::Startup) {
            return self.startup_environment();
        }
        self.effect(Effect::Reads("the environment (IOEnv)".into()));
        Ok(self.environment_map())
    }

    fn environment_map(&mut self) -> &BTreeMap<String, String> {
        let env_overrides = &self.config.env;
        self.env.get_or_insert_with(|| {
            let mut vars: BTreeMap<String, String> = std::env::vars_os()
                .map(|(k, v)| {
                    (
                        k.to_string_lossy().into_owned(),
                        v.to_string_lossy().into_owned(),
                    )
                })
                .collect();
            for (k, v) in env_overrides {
                match v {
                    Some(v) => vars.insert(k.clone(), v.clone()),
                    None => vars.remove(k),
                };
            }
            vars
        })
    }

    /// IOUtils requires tuples for commands and templates and records for TXT options.
    /// A failed options cast returns an error record
    fn java_classes(&mut self, op: &str, args: &[CV], classes: &[HeldClass]) -> Option<R<CV>> {
        let fcn = |i: usize| classes.get(i) == Some(&HeldClass::Function);
        let not_seq = |name: &str, i: usize| {
            Some(Err(eval_error(format!(
                "The argument of {name} should be a sequence, but instead it is:\n{}",
                args[i]
            ))))
        };
        let mut cast = |name: &str| {
            Some(Ok(self.exec_record(
                1,
                String::new(),
                format!(
                    "{name} error invalid parameters: java.lang.ClassCastException: class tlc2.value.impl.FcnRcdValue cannot be cast to class tlc2.value.impl.RecordValue (tlc2.value.impl.FcnRcdValue and tlc2.value.impl.RecordValue are in unnamed module of loader 'app')"
                ),
            )))
        };
        match op {
            "IOUtils!IOExec" if fcn(0) => not_seq("IOExec", 0),
            "IOUtils!IOEnvExec" if fcn(1) => not_seq("IOEnvExec", 1),
            "IOUtils!IOExecTemplate" if fcn(0) || fcn(1) => {
                not_seq("IOExecTemplate", if fcn(0) { 0 } else { 1 })
            }
            "IOUtils!IOEnvExecTemplate" if fcn(1) || fcn(2) => {
                not_seq("IOEnvExecTemplate", if fcn(1) { 1 } else { 2 })
            }
            "IOUtils!Serialize" if fcn(2) => cast("Serialize"),
            "IOUtils!Deserialize" if fcn(1) => cast("Deserialize"),
            _ => None,
        }
    }

    /// `p` resolved against the I/O directory as the system resolves it: a `..` steps out
    /// of what the name before it links to, and fails after a directory that is neither on
    /// disk nor made by a write recorded before. Whatever part exists is spelled canonically,
    /// so two spellings of one file, through `..` or a link, are one file to the writes
    fn path(&mut self, p: &str, op: &str) -> R<PathBuf> {
        use std::path::Component;
        let raw = Path::new(p);
        // absolute, so a `..` past the I/O directory's own name, such as `../data.json`
        // from the default `.`, steps into its parent
        let full = if raw.is_absolute() {
            raw.to_path_buf()
        } else {
            let joined = self.config.io_dir.join(raw);
            std::path::absolute(&joined).unwrap_or(joined)
        };
        let missing = || eval_error(format!("{op}: {p}: No such file or directory"));
        let mut cur = PathBuf::new();
        for c in full.components() {
            match c {
                Component::CurDir => {}
                Component::ParentDir => {
                    if self.is_dir(&cur) {
                        cur = self.canonical(&cur).ok_or_else(missing)?;
                    } else {
                        let on_disk = self.on_disk(&cur);
                        if !self.made_dir(&on_disk)? {
                            return Err(missing());
                        }
                    }
                    cur.pop();
                }
                c => cur.push(c),
            }
        }
        let path = self.on_disk(&cur);
        if let Some((target, stage)) = &self.dump
            && &path == target
        {
            return Ok(stage.clone());
        }
        Ok(path)
    }

    /// `p` with the part of it that exists spelled canonically, links followed
    fn on_disk(&mut self, p: &Path) -> PathBuf {
        let mut base = p.to_path_buf();
        let mut rest = Vec::new();
        loop {
            if let Some(mut c) = self.canonical(&base) {
                for r in rest.iter().rev() {
                    c.push(r);
                }
                return c;
            }
            match (base.file_name().map(|f| f.to_os_string()), base.parent()) {
                (Some(f), Some(up)) => {
                    rest.push(f);
                    base = up.to_path_buf();
                }
                _ => return p.to_path_buf(),
            }
        }
    }

    fn disk(&mut self) -> (DiskProbes<'_>, impl Iterator<Item = file::Write<'_>>) {
        let from = self
            .last_run
            .map_or(0, |l| l.writes)
            .max(self.startup_writes);
        let probes = DiskProbes {
            live: self.mode.after_startup(),
            count: self.last_run.map_or(0, |l| l.count),
            replay: self.replay.as_ref(),
            recorded: &mut self.io.probed,
        };
        (probes, self.io.writes.iter().skip(from).map(Write::pending))
    }

    fn probe(&mut self, kind: &str, p: &Path, live: impl FnOnce() -> Probe) -> Probe {
        self.disk().0.probe(kind, p, live)
    }
}

struct DiskProbes<'a> {
    live: bool,
    count: usize,
    replay: Option<&'a Record>,
    recorded: &'a mut Probed,
}

impl DiskProbes<'_> {
    fn identity(&mut self, p: &Path) -> file::Identity {
        match self.probe("identity", p, || Probe::Identity(file::Identity::lookup(p))) {
            Probe::Identity(identity) => identity,
            _ => file::Identity::Unknown,
        }
    }

    /// What looking up `kind` of `p` found, as the record replayed holds it, as an earlier
    /// round of this generation found it, or as the disk answers now: after the same process
    /// the answer is the same, though a later process may have changed the disk since
    fn probe(&mut self, kind: &str, p: &Path, live: impl FnOnce() -> Probe) -> Probe {
        if self.live {
            return live();
        }
        let count = self.count;
        let key = format!("{count}:{kind}:{}", p.display());
        let found = self
            .replay
            .as_ref()
            .and_then(|r| r.probed.get(&key).cloned())
            .or_else(|| self.disk.borrow().probed.get(&key).cloned())
            .unwrap_or_else(live);
        self.disk
            .borrow_mut()
            .probed
            .insert(key.clone(), found.clone());
        self.recorded.insert(key, found.clone());
        found
    }
}

impl Builtins {
    /// Where `p` leads, if it exists
    fn canonical(&mut self, p: &Path) -> Option<PathBuf> {
        match self.probe("canonical", p, || Probe::Canonical(p.canonicalize().ok())) {
            Probe::Canonical(c) => c,
            _ => p.canonicalize().ok(),
        }
    }

    /// Whether `p` is a directory
    fn is_dir(&mut self, p: &Path) -> bool {
        match self.probe("dir", p, || Probe::Dir(p.is_dir())) {
            Probe::Dir(d) => d,
            _ => p.is_dir(),
        }
    }

    /// Whether `p` is itself a link, which Java's `CREATE_NEW` finds there even when it
    /// leads nowhere
    fn is_link(&mut self, p: &Path) -> bool {
        let live = || {
            p.symlink_metadata()
                .is_ok_and(|m| m.file_type().is_symlink())
        };
        match self.probe("link", p, || Probe::Link(live())) {
            Probe::Link(l) => l,
            _ => live(),
        }
    }

    /// Whether this user may not open file `p` to write, which Java fails on
    fn write_denied(&mut self, p: &Path) -> bool {
        let live = || {
            effect_io::probe_write(p)
                .is_err_and(|e| e.kind() == std::io::ErrorKind::PermissionDenied)
        };
        match self.probe("denied", p, || Probe::Denied(live())) {
            Probe::Denied(d) => d,
            _ => live(),
        }
    }

    fn made_dir(&mut self, dir: &Path) -> R<bool> {
        let (mut probes, writes) = self.disk();
        for w in writes {
            if w.creates_directory(dir, &mut |p| probes.identity(p))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Records a file write, which the generator performs once the model is generated:
    /// `compile` may run several times, and a write must happen once
    fn write_file(
        &mut self,
        path: &str,
        data: &[u8],
        append: bool,
        mkdir: bool,
        op: &str,
    ) -> R<()> {
        let p = self.path(path, op)?;
        // CSVWrite opens the file where it is, which fails without its directory
        if !mkdir
            && let Some(dir) = p.parent()
            && !dir.as_os_str().is_empty()
            && !self.is_dir(dir)
            && !self.made_dir(dir)?
        {
            return Err(eval_error(format!(
                "{op}: {}: no such directory",
                p.display()
            )));
        }
        if self.view(&p)? == FileWas::Dir {
            return Err(eval_error(format!("{op}: {}: is a directory", p.display())));
        }
        self.effect(Effect::Writes(p.display().to_string()));
        self.io.writes.push(Write {
            path: p,
            data: data.to_vec(),
            append,
            mkdir,
        });
        Ok(())
    }

    /// What file `p` held before this round's writes, or since the last process the round
    /// started: what an earlier run over the same inputs saw, when this run replays it, or
    /// else the disk
    fn base(&mut self, p: &Path) -> FileWas {
        if self.mode.after_startup() {
            return on_disk_now(p);
        }
        // the key names the process the read follows, as each may change the file, and 0
        // before the first
        let count = self.last_run.map_or(0, |l| l.count);
        let key = format!("{count}:{}", p.display());
        let before_writes = || {
            // a written file as it was before this run's writes, which the disk no longer
            // holds once a process run performed them
            let flushed = self.disk.borrow().flushed.1.get(p).cloned();
            flushed.or_else(|| self.replay.as_ref()?.files.get(p).cloned())
        };
        let was = self
            .replay
            .as_ref()
            .and_then(|r| r.seen.get(&key).cloned())
            .or_else(|| self.disk.borrow().seen.get(&key).cloned())
            .or_else(|| if count == 0 { before_writes() } else { None })
            .unwrap_or_else(|| on_disk_now(p));
        self.disk.borrow_mut().seen.insert(key.clone(), was.clone());
        self.io.seen.insert(key, was.clone());
        was
    }

    /// What file `p` holds as this round's writes and processes leave it
    fn view(&mut self, p: &Path) -> R<FileWas> {
        let base = self.base(p);
        let (mut probes, writes) = self.disk();
        base.overlay(p, writes, |path| probes.identity(path))
    }

    /// The text of a file, as the writes recorded so far leave it
    fn read_file(&mut self, path: &str, op: &str) -> R<String> {
        let bytes = self.read_bytes(path, op)?;
        String::from_utf8(bytes).map_err(|_| {
            let p = self.path(path, op).map(|p| p.display().to_string());
            eval_error(format!(
                "{op}: {}: stream did not contain valid UTF-8",
                p.unwrap_or_else(|_| path.to_string())
            ))
        })
    }

    /// The bytes of a file, as the writes recorded so far leave it
    fn read_bytes(&mut self, path: &str, op: &str) -> R<Vec<u8>> {
        let p = self.path(path, op)?;
        if is_special(&p) {
            return Err(special_refusal(&p, op).into());
        }
        self.effect(Effect::Reads(p.display().to_string()));
        match self.view(&p)? {
            FileWas::Bytes(b) => Ok(b),
            FileWas::Missing => Err(eval_error(format!(
                "{op}: {}: No such file or directory (os error 2)",
                p.display()
            ))),
            FileWas::Dir => Err(eval_error(format!(
                "{op}: {}: Is a directory (os error 21)",
                p.display()
            ))),
            FileWas::Unreadable(e) => Err(eval_error(format!("{op}: {}: {e}", p.display()))),
        }
    }

    /// Whether file `p` exists as this round's writes and processes leave it, a directory
    /// or a file that cannot be read included
    fn exists(&mut self, p: &Path) -> R<bool> {
        Ok(self.view(p)? != FileWas::Missing)
    }

    /// FromCBOR: the value a sequence of bytes encodes
    fn decode_cbor(&self, v: &CV) -> R<CV> {
        let not_bytes = || {
            eval_error(format!(
                "The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is: {v}"
            ))
        };
        // any function on 1..n is a sequence to TLC's toTuple
        let graph = v.graph().ok_or_else(not_bytes)?;
        let xs = graph
            .iter()
            .enumerate()
            .map(|(i, (k, x))| match k {
                CV::Int(k) if *k == i as i64 + 1 => Ok(x.clone()),
                _ => Err(not_bytes()),
            })
            .collect::<R<Vec<CV>>>()?;
        let bytes = xs
            .iter()
            .map(|x| match x {
                CV::Int(b) => u8::try_from(*b).map_err(|_| not_bytes()),
                _ => Err(not_bytes()),
            })
            .collect::<R<Vec<u8>>>()?;
        cbor::decode(
            &bytes,
            "FromCBOR",
            &|m| self.has_model(m),
            &self.order,
            self.made_at(),
            self.record_mode(),
        )
    }

    /// Whether model value `m` exists for CBOR's decoder: the cfg defines it or a
    /// `TLCModelValue` call made it
    fn has_model(&self, m: &str) -> bool {
        self.config.models.contains(m) || self.made_models.contains(m)
    }

    /// CBORSerialize: writes the value's encoding, encoded whole first, so a value the Java
    /// refuses leaves the file as it was
    fn cbor_serialize(&mut self, path: &str, v: &CV) -> R<CV> {
        let bytes = cbor::encode(v, "CBORSerialize")?;
        self.write_file(path, &bytes, false, true, "CBORSerialize")?;
        Ok(CV::Bool(true))
    }

    /// CBORDeserialize: the value a file's bytes encode
    fn cbor_deserialize(&mut self, path: &str) -> R<CV> {
        let op = format!("CBORDeserialize could not read {path}");
        let p = self.path(path, "CBORDeserialize")?;
        if !self.exists(&p)? {
            self.effect(Effect::Reads(p.display().to_string()));
            return Err(eval_error(format!("{op}: the file does not exist.")));
        }
        if is_special(&p) {
            return Err(special_refusal(&p, "CBORDeserialize").into());
        }
        self.effect(Effect::Reads(p.display().to_string()));
        let bytes = match self.view(&p)? {
            FileWas::Bytes(b) => b,
            FileWas::Dir => {
                return Err(eval_error(format!(
                    "{op}: java.io.IOException: Is a directory"
                )));
            }
            _ => self.read_bytes(path, "CBORDeserialize")?,
        };
        cbor::decode(
            &bytes,
            &op,
            &|m| self.has_model(m),
            &self.order,
            self.made_at(),
            self.record_mode(),
        )
    }

    fn json_serialize(&mut self, path: &str, v: &CV, held: &HeldFields) -> R<CV> {
        if !matches!(v, CV::Tup(_)) && v.record_fields().is_none() {
            return Err(eval_error(format!(
                "JsonSerialize of {v}, which is not a sequence or record"
            )));
        }
        let text = self.printed(|p| json_node(v, Some(p), held))??.0;
        self.write_file(path, text.as_bytes(), false, true, "JsonSerialize")?;
        Ok(CV::Bool(true))
    }

    fn nd_json_serialize(&mut self, path: &str, v: &CV, held: &HeldFields) -> R<CV> {
        let CV::Tup(xs) = v else {
            return Err(eval_error(format!(
                "ndJsonSerialize of {v}, which is not a sequence"
            )));
        };
        let mut text = String::new();
        for (i, x) in xs.iter().enumerate() {
            text.push_str(&self.printed(|p| json_node(x, Some(p), held.elem(i)))??.0);
            text.push('\n');
        }
        self.write_file(path, text.as_bytes(), false, true, "ndJsonSerialize")?;
        Ok(CV::Bool(true))
    }

    fn json_input(&self, j: &serde_json::Value) -> R<CV> {
        let mode = match self.record_mode() {
            RecordMode::Compile => RecordMode::Search(&self.order),
            mode => mode,
        };
        from_json(&self.order, j, mode)
    }

    fn json_deserialize(&mut self, path: &str) -> R<CV> {
        let text = self.read_file(path, "JsonDeserialize")?;
        let j: serde_json::Value = serde_json::from_str(&text)
            .map_err(|e| eval_error(format!("JsonDeserialize: {path}: {e}")))?;
        let v = self.json_input(&j)?;
        // the Java builds each record with its fields in the file's order
        self.note_unsorted_in(&v);
        Ok(v)
    }

    fn nd_json_deserialize(&mut self, path: &str) -> R<CV> {
        let text = self.read_file(path, "ndJsonDeserialize")?;
        let mut out = Vec::new();
        for (i, line) in text.lines().enumerate() {
            // empty lines are skipped, as the ndjson spec says
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let j: serde_json::Value = serde_json::from_str(line).map_err(|e| {
                eval_error(format!("ndJsonDeserialize: {path}: line {}: {e}", i + 1))
            })?;
            out.push(self.json_input(&j)?);
        }
        let v = CV::Tup(out);
        self.note_unsorted_in(&v);
        Ok(v)
    }

    /// CSVWrite: `template` formatted with the values of `v`, each as TLC prints it, appended
    /// as a line. TLC deep-normalizes `v` first (`CSV.write`), so every record in it, also
    /// one built right there, lists its fields in TLC's order of names
    fn csv_write(&mut self, template: &str, v: &CV, path: &str) -> R<CV> {
        let CV::Tup(xs) = v else {
            return Err(eval_error(format!(
                "CSVWrite of {v}, which is not a sequence"
            )));
        };
        let params: Vec<String> = xs.iter().map(|x| self.normalized_string(x)).collect();
        let mut line = java_format(template, &params)?;
        line.push_str(if cfg!(windows) { "\r\n" } else { "\n" });
        self.write_file(path, line.as_bytes(), true, false, "CSVWrite")?;
        Ok(CV::Bool(true))
    }

    /// CSVWriteRecord: the record's field names (when `headers` holds) and then its values,
    /// each as TLC prints it, joined by `delim`, appended as lines. TLC deep-normalizes the
    /// record first (`CSV.writeRecord`), so its fields and every record in its values are in
    /// TLC's order of names, which `record_fields` keeps
    fn csv_write_record(&mut self, r: &CV, delim: &str, headers: bool, path: &str) -> R<CV> {
        let fields = r
            .record_fields()
            .ok_or_else(|| eval_error(format!("CSVWriteRecord of {r}, which is not a record")))?;
        let nl = if cfg!(windows) { "\r\n" } else { "\n" };
        let mut text = String::new();
        if headers {
            let names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
            text.push_str(&names.join(delim));
            text.push_str(nl);
        }
        let vals: Vec<String> = fields
            .iter()
            .map(|(_, v)| self.normalized_string(v))
            .collect();
        text.push_str(&vals.join(delim));
        text.push_str(nl);
        self.write_file(path, text.as_bytes(), true, false, "CSVWriteRecord")?;
        Ok(CV::Bool(true))
    }

    /// The text of file `path` as the writes recorded so far leave it, or `None` when it
    /// does not exist
    fn read_if_exists(&mut self, path: &str, op: &str) -> R<Option<String>> {
        let p = self.path(path, op)?;
        if !self.exists(&p)? {
            self.effect(Effect::Reads(p.display().to_string()));
            return Ok(None);
        }
        self.read_file(path, op).map(Some)
    }

    /// CSVRead: each line of the file, split where Java's `String.split` splits it on
    /// `delim`, as a record of `columns`; `<<>>` for a file that does not exist
    fn csv_read(&mut self, columns: &CV, delim: &str, path: &str) -> R<CV> {
        let CV::Tup(cols) = columns else {
            return Err(eval_error(format!(
                "CSVRead of the columns {columns}, which are not a sequence"
            )));
        };
        // the Java reads the columns' names only once it has a file to read
        let Some(text) = self.read_if_exists(path, "CSVRead")? else {
            return Ok(CV::Tup(Vec::new()));
        };
        let names = cols
            .iter()
            .map(|c| match c {
                CV::Str(n) => Ok(n.to_string()),
                _ => Err(eval_error(format!(
                    "CSVRead of the column {c}, which is no string"
                ))),
            })
            .collect::<R<Vec<String>>>()?;
        let mut out = Vec::new();
        for line in java_lines(&text) {
            let vals = java_split(line, delim)?;
            // TLC's Java pairs the names and the values as given, which leaves a record it
            // cannot use when their counts differ
            if vals.len() != names.len() {
                return Err(format!(
                    "CSVRead of a line with {} fields for {} columns, which TLC's Java leaves malformed",
                    vals.len(),
                    names.len()
                ).into());
            }
            out.push(CV::input_record(
                names
                    .iter()
                    .map(|n| self.order.name(n.clone()))
                    .zip(vals.into_iter().map(|s| self.order.string(s)))
                    .collect(),
                self.record_mode(),
            )?);
        }
        Ok(CV::Tup(out))
    }

    /// CSVRecords: how many lines the file has, 0 for one that does not exist
    fn csv_records(&mut self, path: &str) -> R<CV> {
        Ok(CV::Int(match self.read_if_exists(path, "CSVRecords")? {
            Some(text) => java_lines(&text).len() as i64,
            None => 0,
        }))
    }

    fn process_frame(&self) -> bool {
        self.in_assume() || (self.in_post() && self.post.is_some())
    }

    fn process_refusal(op: &str) -> crate::cv::Fault {
        per_state(
            op,
            "a process TLC runs each time it evaluates the call, which requires an ASSUME or a live POSTCONDITION",
        ).into()
    }

    /// IOUtils' process operators: runs `cmd`, a sequence of strings, each first formatted
    /// with `params` as Java's `String.format` does for the template operators, in the I/O
    /// directory with the environment plus `env`, and gives its exit value and output. TLC
    /// runs it each time it evaluates the call
    fn exec(&mut self, op: &'static str, env: Option<&CV>, cmd: &CV, params: Option<&CV>) -> R<CV> {
        if !self.process_frame() {
            return Err(Self::process_refusal(op));
        }
        let strings = |v: &CV, what: &str| -> R<Vec<String>> {
            let CV::Tup(xs) = v else {
                return Err(eval_error(format!(
                    "{op} of {v}, which is not a sequence of {what}"
                )));
            };
            xs.iter()
                .map(|x| match x {
                    CV::Str(s) => Ok(s.to_string()),
                    _ => Err(eval_error(format!(
                        "{op} of {v}, which holds {x}, not a string"
                    ))),
                })
                .collect()
        };
        let mut argv = strings(cmd, "strings")?;
        if let Some(ps) = params {
            let ps = strings(ps, "strings")?;
            for a in &mut argv {
                *a = java_format(a, &ps)
                    .map_err(|m| eval_error(m.message().replacen("CSVWrite", op, 1)))?;
            }
        }
        let vars: Vec<(String, String)> = match env {
            None => Vec::new(),
            Some(e) => e
                .record_fields()
                .ok_or_else(|| {
                    eval_error(format!(
                        "{op} of the environment {e}, which is not a record"
                    ))
                })?
                .into_iter()
                // TLC passes a string as it is and any other value as it prints it
                .map(|(k, v)| match v {
                    CV::Str(s) => Ok((k, s.into_text())),
                    v => Ok((k, self.held_string(&v, HeldFields::UNKNOWN)?)),
                })
                .collect::<R<_>>()?,
        };
        if argv.is_empty() {
            return Err(eval_error(format!("{op} of an empty command")));
        }
        // the call's key names the command, what it adds to the environment and the
        // directory, and which run of that call this is
        let call = serde_json::json!([argv, vars, self.config.io_dir]).to_string();
        let n = {
            let n = self.runs.entry(call.clone()).or_default();
            *n += 1;
            *n
        };
        let key = format!("{call}#{n}");
        self.volatile();
        self.effect(Effect::Runs(argv.join(" ")));
        let known = if self.mode.after_startup() {
            None
        } else {
            self.replay
                .as_ref()
                .and_then(|r| r.ran.get(&key).cloned())
                .or_else(|| self.disk.borrow().ran.get(&key).cloned())
        };
        let ran = match known {
            Some(r) => r,
            None if self.mode == Replay::Startup => {
                return Err(self.miss(format!("{op} running {}", argv.join(" "))).into());
            }
            None if self.effects == Effects::Withhold => {
                self.meta.withheld();
                return Err(format!(
                    "{op} runs {}, which --no-effects forbids and no --io-replay record holds",
                    argv.join(" ")
                )
                .into());
            }
            None => {
                let r = if let Some(post) = &mut self.post {
                    if self.io.writes.len() > self.startup_writes {
                        crate::meta::withheld();
                        return Err("a process cannot observe unpublished writes".into());
                    }
                    let permit = post.authorize_process().map_err(|e| {
                        crate::meta::withheld();
                        e.to_string()
                    })?;
                    Self::run_process(&self.config, permit, op, &argv, &vars)?
                } else {
                    self.flush_writes()?;
                    GENERATION.with_borrow_mut(|run| {
                        let (gate, start) = run.live()?;
                        let permit = gate.authorize_process(start).map_err(|e| e.to_string())?;
                        Self::run_process(&self.config, permit, op, &argv, &vars)
                    })?
                };
                if !self.mode.after_startup() {
                    self.disk.borrow_mut().ran.insert(key.clone(), r.clone());
                }
                r
            }
        };
        self.io.ran.insert(key, ran.clone());
        let writes = self.io.writes.len();
        // the process may have changed any file, so later reads look again
        let count = self.last_run.map_or(0, |l| l.count) + 1;
        self.last_run = Some(LastRun { count, writes });
        let (exit, stdout, stderr) = ran;
        Ok(self.exec_record(exit, stdout, stderr))
    }

    /// The record IOUtils' process and serialization operators give, which the Java builds
    /// and TLC prints with its fields as the Java lists them
    fn exec_record(&mut self, exit: i64, stdout: String, stderr: String) -> CV {
        self.java_record(
            self.order.record(vec![
                ("exitValue".into(), CV::Int(exit)),
                ("stdout".into(), self.order.string(stdout)),
                ("stderr".into(), self.order.string(stderr)),
            ]),
            &["exitValue", "stdout", "stderr"],
        )
    }

    /// Notes that TLC's Java built record `v` with its fields in the order `fields`, which
    /// TLC prints it in rather than its order of names
    fn java_record(&mut self, v: CV, fields: &[&str]) -> CV {
        let fields: Vec<String> = fields.iter().map(|f| f.to_string()).collect();
        if !self.java_records.iter().any(|(x, _)| *x == v) {
            self.java_records.push((v.clone(), fields));
        }
        v
    }

    /// Performs the file writes recorded so far that no process run has performed, as TLC
    /// has written them before it starts the next process
    fn flush_writes(&self) -> R<()> {
        if self.effects == Effects::Withhold {
            self.meta.withheld();
            return Err("a file write before a process, which --no-effects forbids".into());
        }
        let io = &self.io;
        {
            let (done, before) = &mut self.disk.borrow_mut().flushed;
            let start = (*done).max(self.startup_writes);
            if start < io.writes.len() {
                apply_writes(&io.writes[start..], before)?;
                *done = io.writes.len();
            }
            Ok(())
        }
    }

    fn run_process(
        config: &Config,
        permit: ProcessPermit<'_>,
        op: &str,
        argv: &[String],
        vars: &[(String, String)],
    ) -> R<Ran> {
        let args: Vec<_> = argv[1..].iter().map(Into::into).collect();
        let env: Vec<_> = config
            .env
            .iter()
            .map(|(k, v)| (k.into(), v.as_ref().map(Into::into)))
            .chain(vars.iter().map(|(k, v)| (k.into(), Some(v.into()))))
            .collect();
        let out = effect_io::process_with(
            permit,
            effect_io::Process {
                program: argv[0].as_ref(),
                args: &args,
                cwd: Some(&config.io_dir),
                env: &env,
            },
            crate::run_external_command,
        )
        .map_err(|e| eval_error(format!("{op}: Cannot run program \"{}\": {e}", argv[0])))?;
        Ok((
            exit_value(&out.status),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ))
    }

    /// IOUtils' Serialize in the TXT format, which writes string `v` to `dest` with the
    /// options' charset and open options and reports how that went; `None` where TLC reports
    /// a Java exception's text the generator does not reproduce
    fn serialize(&mut self, v: &CV, dest: &CV, opts: &CV) -> Option<R<CV>> {
        let txt = match txt_options(opts, "Serialize") {
            Ok(Some(o)) => o,
            Ok(None) => return None,
            Err(m) => return Some(Err(m)),
        };
        let (CV::Str(payload), CV::Str(path)) = (v, dest) else {
            return None;
        };
        let Some(open) = &txt.open else {
            return None;
        };
        if !txt.charset_holds(payload) {
            return None;
        }
        let failed = |this: &mut Self, m: String| {
            Ok(this.exec_record(
                1,
                String::new(),
                format!("Serialize error writing to the file: {m}"),
            ))
        };
        let mut set = BTreeMap::new();
        for o in open {
            match OPEN_OPTIONS.iter().find(|x| **x == o.as_str()) {
                Some(x) => set.insert(*x, ()),
                None => {
                    return Some(failed(
                        self,
                        format!(
                            "java.lang.IllegalArgumentException: No enum constant java.nio.file.StandardOpenOption.{o}"
                        ),
                    ));
                }
            };
        }
        // Files.writeString opens with CREATE, TRUNCATE_EXISTING and WRITE when given none
        if set.is_empty() {
            set.extend([("CREATE", ()), ("TRUNCATE_EXISTING", ()), ("WRITE", ())]);
        }
        let has = |o: &str| set.contains_key(o);
        // TLC may replay a trace. Only a full replacement has the same effect on replay
        if self.ordered_alias()
            && !(has("CREATE") && has("TRUNCATE_EXISTING") && !has("CREATE_NEW"))
        {
            self.skipped_effect();
            return None;
        }
        if has("READ") {
            return Some(failed(
                self,
                "java.lang.IllegalArgumentException: READ not allowed".into(),
            ));
        }
        if has("APPEND") && has("TRUNCATE_EXISTING") {
            return Some(failed(
                self,
                "java.lang.IllegalArgumentException: APPEND + TRUNCATE_EXISTING not allowed".into(),
            ));
        }
        // options that change how the file is kept on disk, not what it holds, are left to
        // TLC
        if has("DELETE_ON_CLOSE") || has("SPARSE") || has("SYNC") || has("DSYNC") {
            return None;
        }
        Some(self.serialize_txt(payload, path, &has, failed))
    }

    fn serialize_txt(
        &mut self,
        payload: &str,
        path: &str,
        has: &dyn Fn(&str) -> bool,
        failed: impl Fn(&mut Self, String) -> R<CV>,
    ) -> R<CV> {
        let p = match self.path(path, "Serialize") {
            Ok(p) => p,
            Err(_) => {
                return failed(self, format!("java.nio.file.NoSuchFileException: {path}"));
            }
        };
        // Java writes without reading what was there, where reading a pipe would take it
        if is_special(&p) {
            return Err(special_refusal(&p, "Serialize").into());
        }
        self.effect(Effect::Reads(p.display().to_string()));
        let was = self.view(&p)?;
        let is_dir = was == FileWas::Dir;
        // Java writes bytes without decoding what was there, so any bytes may be replaced;
        // it reads none, so a file it may write but not read takes a write that replaces or
        // extends it whole
        let whole = has("TRUNCATE_EXISTING") || has("APPEND");
        let prior = match was {
            FileWas::Missing if has("CREATE_NEW") && self.is_link(&p) => {
                // CREATE_NEW finds the link itself and makes nothing where it leads
                return failed(
                    self,
                    format!("java.nio.file.FileAlreadyExistsException: {path}"),
                );
            }
            FileWas::Missing => None,
            FileWas::Dir => Some(Vec::new()),
            FileWas::Bytes(b) => Some(b),
            FileWas::Unreadable(_) if whole || has("CREATE_NEW") || self.write_denied(&p) => {
                Some(Vec::new())
            }
            FileWas::Unreadable(e) => {
                return Err(format!(
                    "Serialize over part of {}, which the generator cannot read to keep the rest: {e}",
                    p.display()
                ).into());
            }
        };
        let missing_dir = match p.parent() {
            Some(d) => !d.as_os_str().is_empty() && !self.is_dir(d) && !self.made_dir(d)?,
            None => false,
        };
        match &prior {
            None if missing_dir || !(has("CREATE") || has("CREATE_NEW")) => {
                return failed(self, format!("java.nio.file.NoSuchFileException: {path}"));
            }
            Some(_) if has("CREATE_NEW") => {
                return failed(
                    self,
                    format!("java.nio.file.FileAlreadyExistsException: {path}"),
                );
            }
            Some(_) if is_dir => {
                return failed(
                    self,
                    format!("java.nio.file.FileSystemException: {path}: Is a directory"),
                );
            }
            // a file this user may not write, which Java opens and fails on; opening it to
            // write without truncating leaves it as it was
            Some(_) if self.write_denied(&p) => {
                return failed(self, format!("java.nio.file.AccessDeniedException: {path}"));
            }
            _ => {}
        }
        // without APPEND or TRUNCATE_EXISTING the payload overwrites the file from its start
        // and leaves what lies past it
        let payload = payload.as_bytes();
        let (data, append) = match prior {
            Some(_) if has("APPEND") => (payload.to_vec(), true),
            Some(old) if !has("TRUNCATE_EXISTING") && old.len() > payload.len() => {
                ([payload, &old[payload.len()..]].concat(), false)
            }
            _ => (payload.to_vec(), false),
        };
        self.write_file(path, &data, append, false, "Serialize")?;
        Ok(self.exec_record(
            0,
            "Finish writing to the file with success!".into(),
            String::new(),
        ))
    }

    /// IOUtils' Deserialize in the TXT format: the file's text as `stdout`, or the error
    /// reading it gave
    fn deserialize(&mut self, src: &CV, opts: &CV) -> Option<R<CV>> {
        let txt = match txt_options(opts, "Deserialize") {
            Ok(Some(o)) => o,
            Ok(None) => return None,
            Err(m) => return Some(Err(m)),
        };
        let CV::Str(path) = src else {
            return None;
        };
        let failed = |this: &mut Self, m: String| {
            this.exec_record(
                1,
                String::new(),
                format!("Deserialize error reading from the file: {m}"),
            )
        };
        let p = match self.path(path, "Deserialize") {
            Ok(p) => p,
            Err(m) if m.is_tlc_error() => {
                return Some(Ok(failed(
                    self,
                    format!("java.nio.file.NoSuchFileException: {path}"),
                )));
            }
            Err(m) => return Some(Err(m)),
        };
        if is_special(&p) {
            return Some(Err(special_refusal(&p, "Deserialize").into()));
        }
        self.effect(Effect::Reads(p.display().to_string()));
        let viewed = match self.view(&p) {
            Ok(was) => was,
            Err(e) => return Some(Err(e)),
        };
        Some(Ok(match viewed {
            FileWas::Missing => failed(self, format!("java.nio.file.NoSuchFileException: {path}")),
            FileWas::Dir => failed(self, "java.io.IOException: Is a directory".into()),
            FileWas::Bytes(bytes) => match String::from_utf8(bytes) {
                Ok(text) if txt.charset_holds(&text) => self.exec_record(0, text, String::new()),
                Err(e) if !txt.ascii => failed(
                    self,
                    format!(
                        "java.nio.charset.MalformedInputException: Input length = {}",
                        java_malformed_len(e.as_bytes())
                    ),
                ),
                // a file with characters outside an ASCII charset fails to decode in Java
                _ => return None,
            },
            // a read error whose Java text the generator does not reproduce
            FileWas::Unreadable(_) => return None,
        }))
    }

    /// RandomSubset(k, S): `k` members of finite set `S` drawn without replacement, or all
    /// of them when `k` is larger; samples lazily over intervals, products, function sets,
    /// record sets and power sets without enumerating them.
    fn random_subset(&mut self, k: &CV, s: &CV) -> R<CV> {
        if let Some(v) = self.replay_draw(DrawCall::RandomSubset(k, s))? {
            return Ok(v);
        }
        let CV::Int(k) = k else {
            return Err(k.argument_error(format!("RandomSubset of {k}, which is no integer")));
        };
        self.random_domain(s, "RandomSubset")?;
        // only the sampler rejects a negative size, after the module checks the set
        if *k < 0 {
            return Err(crate::cv::eval_error(format!(
                "RandomSubset of {k} elements"
            )));
        }
        if let Some(sampled) = self.lazy_random_subset(*k as usize, s)? {
            return Ok(sampled);
        }
        let mut xs = self.normalized_members(s, "RandomSubset")?;
        self.drawing("RandomSubset")?;
        let k = (*k as usize).min(xs.len());
        // a partial Fisher-Yates shuffle draws the first k
        for i in 0..k {
            let j = i + self.below((xs.len() - i) as u64) as usize;
            xs.swap(i, j);
        }
        xs.truncate(k);
        Ok(CV::set(&self.order.tracker, xs))
    }

    fn below_u128(&mut self, n: u128) -> u128 {
        if n <= u128::from(u64::MAX) {
            return u128::from(self.below(n as u64));
        }
        // Unbiased rejection sampling over 128 bits.
        let threshold = n.wrapping_neg() % n;
        loop {
            let hi = u128::from(self.next_u64());
            let lo = u128::from(self.next_u64());
            let r = (hi << 64) | lo;
            if r >= threshold {
                return r % n;
            }
        }
    }

    fn lazy_random_subset(&mut self, k: usize, s: &CV) -> R<Option<CV>> {
        let CV::Sym(sym) = s else {
            return Ok(None);
        };
        if !matches!(
            &**sym,
            Sym::Interval(..)
                | Sym::Product(_)
                | Sym::FuncSet(..)
                | Sym::RecSet(_)
                | Sym::Subset(_)
        ) {
            return Ok(None);
        }
        if s.tlc_is_empty_in(Some(&self.order))? {
            self.drawing("RandomSubset")?;
            return Ok(Some(CV::set(&self.order.tracker, Vec::new())));
        }
        if s.is_finite_shape() != Some(true) {
            return Ok(None);
        }
        // TLC constructs the enumerator even for a zero draw. A power
        // set needs its full size, while product samplers can use a big
        // integer for the product but must list each factor separately
        let size = |v: &CV| v.tlc_size_in(Some(&self.order)).map(|_| ());
        match &**sym {
            Sym::Subset(_) | Sym::Interval(..) => size(s)?,
            Sym::FuncSet(d, r) => {
                size(d)?;
                size(r)?;
            }
            Sym::RecSet(fields) => fields.iter().try_for_each(|(_, v)| size(v))?,
            Sym::Product(sets) => sets.iter().try_for_each(size)?,
            _ => return Ok(None),
        }
        self.drawing("RandomSubset")?;
        if k == 0 {
            return Ok(Some(CV::set(&self.order.tracker, Vec::new())));
        }
        match s.count() {
            Some(0) => Ok(Some(CV::set(&self.order.tracker, Vec::new()))),
            Some(n) => {
                let take = (k as u128).min(n);
                if take > u128::from(self.max_set_size()) {
                    return Err(eval_error(format!(
                        "Attempted to construct a set with too many elements (>{}).",
                        self.max_set_size()
                    )));
                }
                let take = take as usize;
                let mut chosen = std::collections::HashSet::with_capacity(take);
                for j in (n - take as u128)..n {
                    let t = self.below_u128(j + 1);
                    if !chosen.insert(t) {
                        chosen.insert(j);
                    }
                }
                let mut out = Vec::with_capacity(take);
                for idx in chosen {
                    out.push(unrank_cv(&self.order, s, idx)?);
                }
                Ok(Some(CV::set(&self.order.tracker, out)))
            }
            None => {
                // Finite set with cardinality > u128::MAX: draw directly with `self.draw`.
                if (k as u64) > self.max_set_size() {
                    return Err(eval_error(format!(
                        "Attempted to construct a set with too many elements (>{}).",
                        self.max_set_size()
                    )));
                }
                let mut out: Vec<CV> = Vec::with_capacity(k);
                while out.len() < k {
                    let v = self.draw(s)?;
                    if !out.contains(&v) {
                        out.push(v);
                    }
                }
                Ok(Some(CV::set(&self.order.tracker, out)))
            }
        }
    }

    /// RandomSetOfSubsets(k, n, S): `k` subsets of `S`, each holding each member of `S` with
    /// probability `n / Cardinality(S)`, as a set, so duplicates count once
    fn random_set_of_subsets<'a>(
        &mut self,
        operation: impl FnOnce(&'a CV, &'a CV, &'a CV) -> DrawCall<&'a CV>,
        k: &'a CV,
        n: &'a CV,
        s: &'a CV,
    ) -> R<CV> {
        let call = operation(k, n, s);
        let op = call.name();
        if let Some(v) = self.replay_draw(call)? {
            return Ok(v);
        }
        let natural = |arg: &CV| match arg {
            CV::Int(n @ 0..) => Ok(*n),
            _ => Err(arg.argument_error(format!("{op} expects a natural number, got {arg}"))),
        };
        let (k, n) = (natural(k)?, natural(n)?);
        self.random_domain(s, op)?;
        let xs = self.normalized_members(s, op)?;
        // TLC refuses more picks than SUBSET S has members
        if xs.len() < 63 && k as u128 > 1u128 << xs.len() {
            return Err(eval_error(format!(
                "{op} of {k} picks from the {} subsets of {s}",
                1u128 << xs.len()
            )));
        }
        if n as usize > xs.len() {
            return Err(eval_error(format!(
                "{op} of {n} out of {} elements",
                xs.len()
            )));
        }
        self.drawing(op)?;
        let mut out = Vec::new();
        for _ in 0..k {
            let mut t = Vec::new();
            for x in &xs {
                // keep x with probability n / |S|
                if self.below(xs.len() as u64) < n as u64 {
                    t.push(x.clone());
                }
            }
            out.push(CV::set(&self.order.tracker, t));
        }
        Ok(CV::set(&self.order.tracker, out))
    }

    /// Randomization requires a finite EnumerableValue before it attempts a draw
    fn random_domain(&self, s: &CV, op: &str) -> R<()> {
        if s.tlc_enumerable_class() != crate::cv::TlcEnumerableClass::Enumerable
            || !s.finite_in(Some(&self.order))?
        {
            return Err(
                s.argument_error(format!("{op} of {s}, which is not a finite enumerable set"))
            );
        }
        Ok(())
    }

    /// The members of finite set `s`, which the Java normalizes before it draws, so a set
    /// whose members TLC cannot compare fails even when nothing is drawn
    fn normalized_members(&self, s: &CV, op: &str) -> R<Vec<CV>> {
        s.check_union_enumeration()?;
        let xs = s.elems()?;
        if crate::stage::sort_stops(&xs, &self.order) {
            return Err(crate::cv::eval_error(format!(
                "{op} of {s}, whose members TLC cannot compare"
            )));
        }
        Ok(xs)
    }

    /// Refuses a draw outside every frame, which TLC makes anew for each state, and marks the
    /// frame as drawing
    fn drawing(&mut self, op: &'static str) -> R<()> {
        if !self.in_frame() {
            return Err(
                per_state(op, "a new value each time TLC evaluates it, for each state").into(),
            );
        }
        if matches!(self.config.seed, Seed::Given(_)) {
            return self.lost_draw(op);
        }
        if matches!(self.config.seed, Seed::Random) {
            self.effect(Effect::Reads(format!("a random seed ({op})")));
        }
        self.mark_drawn(op);
        Ok(())
    }

    /// Even a definition TLC never reads again advances the shared startup stream
    fn lost_draw<T>(&mut self, op: &str) -> R<T> {
        let reason = format!(
            "{op} under -seed {}: cannot reproduce TLC's draw order for this set",
            self.config.seed.stream() as i64
        );
        self.enumerable = DrawStream::Lost(reason.clone());
        Err(reason.into())
    }

    /// TLCGetOrDefault(k, d): register `k` as the ASSUMEs left it, or `d` when it was never
    /// set or `k` names no register, a negative index included
    fn tlc_get_or_default(&mut self, k: &CV, d: &CV) -> R<CV> {
        let register =
            matches!(k, CV::Int(i) if *i >= 0) || matches!(k, CV::Str(s) if s.starts_with("s:"));
        // SpecProcessor computes constant definitions before a checker or
        // simulator holds registers. Keep that default even after an ASSUME
        // writes the register. A direct read in an ASSUME remains volatile
        if !register || self.before_checker() {
            return Ok(d.clone());
        }
        if !self.in_assume() {
            return Err(per_state(
                "TLCGetOrDefault",
                "a register TLC keeps for each worker as it explores",
            )
            .into());
        }
        self.volatile();
        Ok(self.register(k).unwrap_or_else(|| d.clone()))
    }
}

impl Builtins {
    /// SVG's SVGElemToString of element `e`, held as `held`: the element's tag with its
    /// attributes, its inner text with `<<` and `>>` escaped, then its children, the
    /// attributes and a record of children in the order TLC holds them (`held_order`)
    fn svg_elem(&self, e: &CV, held: &HeldFields, pure: bool) -> R<String> {
        let bad = |m: String| eval_error(format!("SVGElemToString: {m}"));
        let (CV::Rec(_) | CV::ReplayRecord(_)) = e else {
            return Err(bad(format!("an SVG element must be a record, not {e}")));
        };
        let string = |f: &str| match e.field(f) {
            Ok(CV::Str(s)) => Ok(s),
            Ok(v) => Err(bad(format!("the {f} {v} is not a string"))),
            Err(_) => Err(bad(format!("{e} has no field {f}"))),
        };
        let name = string("name")?;
        let attrs_v = e
            .field("attrs")
            .map_err(|_| bad(format!("{e} has no field attrs")))?;
        let attrs = attrs_v
            .record_fields()
            .ok_or_else(|| bad(format!("the attributes {attrs_v} are not a record")))?;
        let attrs = self.held_order(&attrs_v, &attrs, held.field("attrs"), SvgRead::Attrs)?;
        let mut out = format!("<{name}");
        for (n, v) in attrs {
            let CV::Str(v) = v else {
                return Err(bad(format!("the attribute {n} is {v}, not a string")));
            };
            let _ = write!(out, " {}='{v}'", n.replace('_', "-"));
        }
        out.push('>');
        out.push_str(
            &string("innerText")?
                .replace("<<", "&lt;&lt;")
                .replace(">>", "&gt;&gt;"),
        );
        let children = e
            .field("children")
            .map_err(|_| bad(format!("{e} has no field children")))?;
        let kids = held.field("children");
        let children: Vec<(CV, &HeldFields)> = match &children {
            CV::Tup(xs) => xs
                .iter()
                .enumerate()
                .map(|(i, x)| (x.clone(), kids.elem(i)))
                .collect(),
            CV::Rec(fs) | CV::ReplayRecord(fs) => self
                .held_order(&children, &CV::field_text(fs), kids, SvgRead::Children)?
                .into_iter()
                .map(|(n, v)| (v, kids.field(&n)))
                .collect(),
            CV::Fun(kv) => self
                .order
                .sort_graph(kv.clone())
                .ok_or("SVGElemToString of children on keys TLC orders by when it first saw them")?
                .into_iter()
                .map(|(_, v)| (v, kids.member()))
                .collect(),
            v => return Err(bad(format!("the children {v} are not a tuple or function"))),
        };
        for (c, h) in &children {
            out.push_str(&self.svg_elem(c, h, pure)?);
        }
        let _ = write!(out, "</{name}>");
        // Java constructs a StringValue on every return, including nested elements
        if let Some(at) = self.made_at() {
            if pure && at != crate::cv::MadeAt::AfterSearch && self.order.rank(&out).is_none() {
                return Err(crate::cv::Fault::EffectRequired);
            }
            self.order.intern(&out, at)?;
        }
        Ok(out)
    }

    /// Record `v`'s fields `fs`, held as `held`, in the order `SVGElemToString` lists them,
    /// read as `read`: in TLC's order of names, which it needs to know, for a value held
    /// normalized and for a function whose attributes the Java's `toRcd` normalizes; else
    /// as TLC prints the record (`Printer::fields`), which is as built for a record built
    /// right there, and stops as not known for any other record the spec builds out of
    /// TLC's order, which TLC may hold as built or normalized
    fn held_order(
        &self,
        v: &CV,
        fs: &[(String, CV)],
        held: &HeldFields,
        read: SvgRead,
    ) -> R<Vec<(String, CV)>> {
        let fs = self.in_tlc_order(fs, "SVGElemToString")?;
        if matches!((held, read), (HeldFields::Unknown, SvgRead::Attrs)) {
            let mut key: Vec<_> = fs.iter().map(|(n, _)| n.clone()).collect();
            key.sort();
            if !self.unsorted_records.contains(&key)
                && !self.java_records.iter().any(|(x, _)| x == v)
            {
                return Ok(fs);
            }
        }
        match (held, read) {
            (HeldFields::Normalized, _) | (HeldFields::Function, SvgRead::Attrs) => Ok(fs),
            (
                HeldFields::Record(_) | HeldFields::Tuple(_) | HeldFields::Unknown,
                SvgRead::Attrs | SvgRead::Children,
            )
            | (HeldFields::Function, SvgRead::Children) => self
                .printed(|p| record_in_order(v, &fs, Some(p), held))
                .map_err(|e| format!("SVGElemToString of {e}").into()),
        }
    }

    /// A record's fields in TLC's order, which an operator that lists them in that order
    /// needs to know
    fn in_tlc_order(&self, fs: &[(String, CV)], op: &str) -> R<Vec<(String, CV)>> {
        in_tlc_order(fs, &self.order, op)
    }
}

/// How `SVGElemToString` reads a record-like part of an element, which decides whether a
/// function's order is normalized
#[derive(Clone, Copy, Debug)]
enum SvgRead {
    /// The attributes, which `toRcd` makes a record of, normalizing a function first
    Attrs,
    /// The children, a function among which `toFcnRcd` passes on as TLC holds it
    Children,
}

/// SVG's NodeOfRingNetwork(cx, cy, r, n, m): node `n` of `m` spaced evenly on the circle
/// of radius `r` around (cx, cy), in Java's double arithmetic truncated toward zero as its
/// (int) cast does
fn ring_node(order: &TlcOrder, args: [&CV; 5]) -> R<CV> {
    let [cx, cy, r, n, m] = ints("NodeOfRingNetwork", args)?;
    let angle = (2.0 * std::f64::consts::PI / m as f64) * n as f64;
    let x = (cx as f64 + r as f64 * angle.cos()) as i32;
    let y = (cy as f64 + r as f64 * angle.sin()) as i32;
    Ok(point(order, x, y))
}

/// TLC casts the argument before it can read any record fields
fn svg_record(op: &str, value: &CV, class: Option<&HeldClass>) -> R<()> {
    if !matches!(value, CV::Rec(_) | CV::ReplayRecord(_)) || class == Some(&HeldClass::Function) {
        return Err(eval_error(format!("{op} expected a record, got {value}")));
    }
    match class {
        Some(HeldClass::Plain) => Ok(()),
        _ => Err(format!("{op} needs a value known to be a TLC record").into()),
    }
}

/// SVG's PointOnLine(from, to, k): `from` moved a `k`th of the way to `to`
fn point_on_line(order: &TlcOrder, from: &CV, to: &CV, k: &CV, classes: &[HeldClass]) -> R<CV> {
    // both Java parameters require RecordValue, even for a function printed as a record
    for (i, p) in [from, to].into_iter().enumerate() {
        svg_record("PointOnLine", p, classes.get(i))?;
    }
    let at = |p: &CV, f: &str| match p.field(f) {
        Ok(CV::Int(i)) => int32("PointOnLine", &i),
        _ => Err(eval_error(format!(
            "PointOnLine of {p}, which has no integer {f}"
        ))),
    };
    let [k] = ints("PointOnLine", [k])?;
    let (fx, fy, tx, ty) = (at(from, "x")?, at(from, "y")?, at(to, "x")?, at(to, "y")?);
    // the difference wraps as Java's int subtraction does before it is divided
    let x = (fx as f64 + tx.wrapping_sub(fx) as f64 / k as f64) as i32;
    let y = (fy as f64 + ty.wrapping_sub(fy) as f64 / k as f64) as i32;
    Ok(point(order, x, y))
}

/// `[x |-> x, y |-> y]`
fn point(order: &TlcOrder, x: i32, y: i32) -> CV {
    order.record(vec![
        ("x".into(), CV::Int(x as i64)),
        ("y".into(), CV::Int(y as i64)),
    ])
}

/// `i` as TLC's 32-bit integer
fn int32(op: &str, i: &i64) -> R<i32> {
    i32::try_from(*i).map_err(|_| eval_error(format!("{op} of {i}, past TLC's integers")))
}

/// The integers `xs`, as TLC's 32-bit integers
fn ints<const N: usize>(op: &str, xs: [&CV; N]) -> R<[i32; N]> {
    let mut out = [0; N];
    for (o, x) in out.iter_mut().zip(xs) {
        *o = match x {
            CV::Int(i) => int32(op, i)?,
            _ => return Err(eval_error(format!("{op} of {x}, which is no integer"))),
        };
    }
    Ok(out)
}

/// Statistics' ChiSquare as Apache Commons Math's `ChiSquareTest.chiSquareTest(expected,
/// observed, alpha)` decides it, negated: TRUE when the test does not reject that the
/// observed counts follow the expected ones at significance `alpha`. The counts pair up in
/// the order of their functions' domains
fn chi_square(expected: &CV, actual: &CV, alpha: &str, ord: &TlcOrder) -> R<CV> {
    let bad = |m: String| eval_error(format!("ChiSquare: {m}"));
    // the Java pairs the counts by position, each function's in TLC's order of its domain
    let counts = |f: &CV| -> R<Vec<i64>> {
        let graph = match f {
            CV::Rec(fs) | CV::ReplayRecord(fs) => {
                in_tlc_order(&CV::field_text(fs), ord, "ChiSquare")?
            }
            _ => {
                let g = f
                    .graph()
                    .ok_or_else(|| bad(format!("{f} is not a function")))?;
                let g = ord.sort_graph(g).ok_or(
                    "ChiSquare of a function on strings or model values whose TLC order is not known",
                )?;
                g.into_iter().map(|(_, v)| (String::new(), v)).collect()
            }
        };
        graph
            .into_iter()
            .map(|(_, v)| match v {
                CV::Int(i) => Ok(i),
                v => Err(bad(format!("the count {v} is no integer"))),
            })
            .collect()
    };
    let (e, o) = (counts(expected)?, counts(actual)?);
    let alpha = java_parse_double(alpha)
        .ok_or_else(|| bad(format!("the significance \"{alpha}\" is not a number")))??;
    // a NaN passes the Java's range check, and its test then never rejects
    if alpha <= 0.0 || alpha > 0.5 {
        return Err(bad(format!("the significance {alpha} is outside (0, 0.5]")));
    }
    if e.len() < 2 {
        return Err(bad(format!("{} expected counts, fewer than 2", e.len())));
    }
    if e.len() != o.len() {
        return Err(bad(format!(
            "{} expected counts against {} observed",
            e.len(),
            o.len()
        )));
    }
    if e.iter().any(|&x| x <= 0) || o.iter().any(|&x| x < 0) {
        return Err(bad(
            "an expected count that is not positive or a negative observed one".into(),
        ));
    }
    let (se, so): (f64, f64) = (
        e.iter().map(|&x| x as f64).sum(),
        o.iter().map(|&x| x as f64).sum(),
    );
    // commons-math rescales the expected counts when the totals differ
    let ratio = if (se - so).abs() > 10e-6 {
        so / se
    } else {
        1.0
    };
    let stat: f64 = e
        .iter()
        .zip(&o)
        .map(|(&e, &o)| {
            let e = ratio * e as f64;
            let d = o as f64 - e;
            d * d / e
        })
        .sum();
    let df = (e.len() - 1) as f64;
    let Some(below) = regularized_gamma_p(df / 2.0, stat / 2.0) else {
        return Err(format!(
            "ChiSquare's continued fraction for the statistic {stat} fails to converge, which commons-math raises in words of its own"
        ).into());
    };
    let p = 1.0 - below;
    // commons-math's log-gamma and FastMath round otherwise than these, by far less than
    // this band, so a p-value inside it is no decision this computation can make as the Java
    // does
    if (p - alpha).abs() <= 1e-9 * alpha + 1e-15 {
        return Err(format!(
            "ChiSquare's p-value {p} lies within the rounding error of the significance {alpha}, where commons-math's own arithmetic decides the test"
        ).into());
    }
    // the Java answers FALSE only when the test rejects, so a p-value that is NaN, as when
    // every observed count is 0, answers TRUE
    Ok(CV::Bool(
        p.partial_cmp(&alpha) != Some(std::cmp::Ordering::Less),
    ))
}

/// The regularized lower incomplete gamma function P(a, x) as commons-math 3.2's
/// `Gamma.regularizedGammaP` computes it: the series below `a + 1`, and above it 1 less the
/// continued fraction for Q by the modified Lentz method; None where that fraction diverges
/// or fails to converge, which the Java raises
fn regularized_gamma_p(a: f64, x: f64) -> Option<f64> {
    const EPS: f64 = 1e-14;
    if a.is_nan() || x.is_nan() || a <= 0.0 || x < 0.0 {
        return Some(f64::NAN);
    }
    if x == 0.0 {
        return Some(0.0);
    }
    let front = || (-x + a * x.ln() - ln_gamma(a)).exp();
    if x < a + 1.0 {
        let (mut n, mut an) = (0.0, 1.0 / a);
        let mut sum = an;
        while (an / sum).abs() > EPS && sum < f64::INFINITY {
            n += 1.0;
            an *= x / (a + n);
            sum += an;
        }
        return Some(if sum.is_infinite() {
            1.0
        } else {
            front() * sum
        });
    }
    // Q(a, x) = front / (b0 + a1 / (b1 + a2 / ...)), which the Java takes as front times the
    // reciprocal of the fraction
    let small = 1e-50;
    let ca = |n: f64| 2.0 * n + 1.0 - a + x;
    let cb = |n: f64| n * (a - n);
    let mut h = ca(0.0);
    if h.abs() <= small {
        h = small;
    }
    let (mut d, mut c) = (0.0, h);
    let mut n = 1.0;
    loop {
        // the Java iterates up to Integer.MAX_VALUE times, so one this slow is left to it
        if n >= 100_000.0 {
            return None;
        }
        let mut dn = ca(n) + cb(n) * d;
        if dn.abs() <= small {
            dn = small;
        }
        let mut cn = ca(n) + cb(n) / c;
        if cn.abs() <= small {
            cn = small;
        }
        dn = 1.0 / dn;
        let delta = cn * dn;
        h *= delta;
        if !h.is_finite() {
            return None;
        }
        if (delta - 1.0).abs() < EPS {
            break;
        }
        d = dn;
        c = cn;
        n += 1.0;
    }
    Some(1.0 - front() * (1.0 / h))
}

/// ln Γ(x) for x > 0, by the Lanczos approximation (g = 7, 9 terms), accurate to about 15
/// digits
fn ln_gamma(x: f64) -> f64 {
    const G: f64 = 7.0;
    const C: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    if x < 0.5 {
        // reflection
        let pi = std::f64::consts::PI;
        return (pi / (pi * x).sin()).ln() - ln_gamma(1.0 - x);
    }
    let x = x - 1.0;
    let mut a = C[0];
    let t = x + G + 0.5;
    for (i, c) in C.iter().enumerate().skip(1) {
        a += c / (x + i as f64);
    }
    0.5 * (2.0 * std::f64::consts::PI).ln() + (x + 0.5) * t.ln() - t + a.ln()
}

/// The names Java's `StandardOpenOption` has
const OPEN_OPTIONS: &[&str] = &[
    "READ",
    "WRITE",
    "APPEND",
    "TRUNCATE_EXISTING",
    "CREATE",
    "CREATE_NEW",
    "DELETE_ON_CLOSE",
    "SPARSE",
    "SYNC",
    "DSYNC",
];

/// The options of IOUtils' TXT format
struct TxtOptions {
    /// Whether the charset is an ASCII one rather than UTF-8
    ascii: bool,
    /// The open options Serialize names, `None` when they are not all strings
    open: Option<Vec<String>>,
}

impl TxtOptions {
    /// Whether `text` encodes in the charset as it is, so Java writes or reads it unchanged
    fn charset_holds(&self, text: &str) -> bool {
        !self.ascii || text.is_ascii()
    }
}

/// The length Java's UTF-8 decoder (`String.decodeUTF8_UTF16`) reports in the
/// MalformedInputException for the first malformed sequence of `b`, which is not valid
/// UTF-8: the whole sequence where all its bytes are there, else 1, or 2 for a three-byte
/// sequence cut short whose second byte is already wrong
fn java_malformed_len(b: &[u8]) -> usize {
    let cont = |x: u8| x & 0xc0 == 0x80;
    let mut i = 0;
    while i < b.len() {
        let b1 = b[i];
        let rest = &b[i + 1..];
        match b1 {
            0x00..=0x7f => i += 1,
            0xc2..=0xdf => match rest.first() {
                Some(&b2) if cont(b2) => i += 2,
                _ => return 1,
            },
            0xe0..=0xef => {
                // overlong forms start E0 80..9F
                let bad2 = |b2: u8| (b1 == 0xe0 && b2 & 0xe0 == 0x80) || !cont(b2);
                match rest {
                    [b2, b3, ..] => {
                        // a surrogate, ED A0..BF, is malformed too
                        let surrogate = b1 == 0xed && *b2 >= 0xa0;
                        if bad2(*b2) || !cont(*b3) || surrogate {
                            return 3;
                        }
                        i += 3;
                    }
                    [b2] if bad2(*b2) => return 2,
                    _ => return 1,
                }
            }
            0xf0..=0xf7 => match rest {
                [b2, b3, b4, ..] => {
                    let cp = (u32::from(b1 & 0x07) << 18)
                        | (u32::from(b2 & 0x3f) << 12)
                        | (u32::from(b3 & 0x3f) << 6)
                        | u32::from(b4 & 0x3f);
                    if !cont(*b2) || !cont(*b3) || !cont(*b4) || !(0x10000..=0x10ffff).contains(&cp)
                    {
                        return 4;
                    }
                    i += 4;
                }
                _ => return 1,
            },
            _ => return 1,
        }
    }
    1
}

/// The TXT options of `opts`; `Ok(None)` where TLC reports a Java exception's text or uses a
/// charset the generator does not reproduce, and an error for another format, whose
/// definition TLC then evaluates and fails on
fn txt_options(opts: &CV, op: &str) -> R<Option<TxtOptions>> {
    let Some(fields) = opts.record_fields() else {
        return Ok(None);
    };
    let get = |n: &str| fields.iter().find(|(k, _)| k == n).map(|(_, v)| v);
    match get("format") {
        Some(CV::Str(f)) if f == "TXT" => {}
        Some(CV::Str(f)) => {
            return Err(eval_error(format!(
                "{op} in the {f} format, which TLC evaluates as its definition's CHOOSE over an infinite set"
            )));
        }
        _ => return Ok(None),
    }
    let ascii = match get("charset") {
        Some(CV::Str(c)) => match c.to_ascii_uppercase().as_str() {
            "UTF-8" | "UTF8" => false,
            "US-ASCII" | "ASCII" => true,
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let open = match get("openOptions") {
        Some(CV::Tup(xs)) => xs
            .iter()
            .map(|x| match x {
                CV::Str(s) => Some(s.to_string()),
                _ => None,
            })
            .collect(),
        _ => None,
    };
    Ok(Some(TxtOptions { ascii, open }))
}

/// The exit value Java's `Process.waitFor` reports: the code, or 128 plus the signal that
/// killed the process
fn exit_value(s: &std::process::ExitStatus) -> i64 {
    if let Some(c) = s.code() {
        return c as i64;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(sig) = s.signal() {
            return 128 + sig as i64;
        }
    }
    -1
}

/// The members of finite set `s` in value order, or the error TLC's Randomization gives
/// The Java operators whose arms above take every argument of the types the Java accepts,
/// so any other arguments are the Java's error
const JAVA_TYPED: &[&str] = &[
    "Json!JsonSerialize",
    "Json!ndJsonSerialize",
    "Json!JsonDeserialize",
    "Json!ndJsonDeserialize",
    "CSV!CSVWrite",
    "CSV!CSVWriteRecord",
    "CSV!CSVRead",
    "CSV!CSVRecords",
    "CBOR!CBORSerialize",
    "CBOR!CBORDeserialize",
    "Statistics!ChiSquare",
];

/// `s` as Java's `Double.parseDouble` reads it: `None` for what Java rejects, and an error
/// for a hexadecimal form too long for the generator to round as Java does
fn java_parse_double(s: &str) -> Option<R<f64>> {
    // Java trims every character up to the space
    let t = s.trim_matches(|c: char| c <= ' ');
    let (neg, body) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    let sign = |x: f64| if neg { -x } else { x };
    match body {
        "NaN" => return Some(Ok(f64::NAN)),
        "Infinity" => return Some(Ok(sign(f64::INFINITY))),
        _ => {}
    }
    // a float type suffix, which Java accepts on either form
    let body = body.strip_suffix(['f', 'F', 'd', 'D']).unwrap_or(body);
    if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        let (mant, exp) = hex.split_once(['p', 'P'])?;
        let (int, frac) = mant.split_once('.').unwrap_or((mant, ""));
        let digits = format!("{int}{frac}");
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let exp = exp.strip_prefix('+').unwrap_or(exp);
        if exp.trim_start_matches('-').is_empty()
            || !exp
                .trim_start_matches('-')
                .bytes()
                .all(|b| b.is_ascii_digit())
            || exp.matches('-').count() > 1
        {
            return None;
        }
        let digits = digits.trim_start_matches('0');
        // 13 hex digits hold a double's 53 bits exactly, so no rounding is left to differ
        if digits.len() > 13 {
            return Some(Err(format!(
                "a hexadecimal significance of {} digits, which the generator does not round",
                digits.len()
            )
            .into()));
        }
        let m = u64::from_str_radix(if digits.is_empty() { "0" } else { digits }, 16).ok()?;
        let e: i32 = exp.parse().ok()?;
        let e = e.checked_sub(4 * frac.len() as i32)?;
        return Some(Ok(sign(m as f64 * 2f64.powi(e))));
    }
    // Rust also reads "inf" and "nan", which Java does not
    if !body
        .bytes()
        .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'))
    {
        return None;
    }
    body.parse::<f64>().ok().map(|x| Ok(sign(x)))
}

/// The lines of `text` as Java's `Files.readAllLines` reads them: split at `\n`, `\r` or
/// `\r\n`, with no empty line after a final line break
fn java_lines(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        match rest.find(['\n', '\r']) {
            Some(i) => {
                out.push(&rest[..i]);
                let skip = if rest[i..].starts_with("\r\n") { 2 } else { 1 };
                rest = &rest[i + skip..];
            }
            None => {
                out.push(rest);
                break;
            }
        }
    }
    out
}

/// `line.split(delim)` as Java computes it for a delimiter with no regular expression
/// syntax: trailing empty strings dropped, and the whole line for one with no delimiter
fn java_split(line: &str, delim: &str) -> R<Vec<String>> {
    const META: &str = ".$|()[{^?*+\\";
    if delim.is_empty() || delim.chars().any(|c| META.contains(c)) {
        return Err(format!(
            "CSVRead with the delimiter \"{delim}\", which Java reads as a regular expression"
        )
        .into());
    }
    if line.is_empty() {
        return Ok(vec![String::new()]);
    }
    let mut parts: Vec<String> = line.split(delim).map(str::to_string).collect();
    while parts.len() > 1 && parts.last().is_some_and(String::is_empty) {
        parts.pop();
    }
    // a line of delimiters alone splits into nothing
    if parts.len() == 1 && parts[0].is_empty() {
        parts.clear();
    }
    Ok(parts)
}

/// `p` with its longest part on disk spelled canonically, links resolved, and the rest as
/// given
/// What every refusal of an operator TLC evaluates for each state says, so the generator
/// can add where the spec calls it
pub const PER_STATE: &str = "the generated model does not track it yet";

/// The counters of a run `TLCGet` reads by name
/// The named register TLC's `_Possible` module counts each `_POSSIBLE` predicate's
/// witnesses in
pub const POSSIBLE_REGISTER: &str = "s:_possible";

/// The most register copies `TLCGet("all:named")` builds, a copy of each named register for
/// each worker
const MAX_NAMED_COPIES: u64 = 1 << 20;

const COUNTERS: &[&str] = &["distinct", "generated", "diameter", "queue", "duration"];

/// TLCExt's `ToTrace(CE)`: the states of counterexample `CE`, a record whose `state` is a set
/// of `<<i, s>>`, as the sequence of each `s` in order of `i`
fn to_trace(ce: &CV) -> R<CV> {
    let states = match ce {
        CV::Rec(fs) | CV::ReplayRecord(fs) => fs.iter().find(|(n, _)| n == "state").map(|(_, v)| v),
        _ => None,
    }
    .ok_or_else(|| {
        ce.argument_error(format!(
            "ToTrace of {ce}, which is no counterexample record"
        ))
    })?;
    let mut numbered = Vec::new();
    for p in states.elems()? {
        match p {
            CV::Tup(xs) if xs.len() == 2 => match &xs[0] {
                CV::Int(i) => numbered.push((*i, xs[1].clone())),
                _ => return Err(eval_error(format!("ToTrace: a state numbered {}", xs[0]))),
            },
            _ => return Err(eval_error(format!("ToTrace: {p} is no <<i, state>> pair"))),
        }
    }
    numbered.sort_by_key(|(i, _)| *i);
    Ok(CV::Tup(numbered.into_iter().map(|(_, s)| s).collect()))
}

/// The refusal of a `TLCFP` the generator does not compute as TLC does, for the reason `why`
fn tlc_fp_refusal(why: &str) -> String {
    crate::bundled::override_refusal("TLCExt!TLCFP", why)
}

/// The refusal of operator `op`, which reads or writes `what`
fn per_state(op: &str, what: &str) -> String {
    format!(
        "{op} needs {what}; {PER_STATE} (move the call into an ASSUME or a constant definition, or check this spec with TLC)"
    )
}

/// The text to look for in the spec to find the call a refusal names: the operator and, for
/// `TLCGet("level")`, its string argument
pub fn refused_call(msg: &str) -> Option<String> {
    if !msg.contains(PER_STATE) {
        return None;
    }
    // the refusal follows the context it was raised in, such as `invariant Inv: `
    let rest = msg[..msg.find(PER_STATE)?].rsplit(": ").next()?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        return None;
    }
    let after = &rest[name.len()..];
    Some(match after.strip_prefix("(\"") {
        Some(arg) => format!("{name}(\"{}\")", arg.split('"').next()?),
        None => name,
    })
}

/// The RECURSIVE operator a refusal names because it recurses on a runtime value
pub fn refused_recursion(msg: &str) -> Option<String> {
    let before = &msg[..msg.find(crate::stage::RUNTIME_RECURSION)?];
    let name = before
        .rsplit_once(": calls nest past")?
        .0
        .rsplit(": ")
        .next()?;
    (!name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        .then(|| name.to_string())
}

/// The one kind of scalar a graph's nodes and edge endpoints all are. TLC's `compareTo` orders
/// two scalars of one kind totally and without error, and normalizing them changes nothing, so
/// its UndirectedGraphs override reads such a graph without error and finds an endpoint among
/// the nodes by equality alone
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ScalarKind {
    Int,
    Bool,
    Str,
    /// Model values of one type (`model_type`), None for untyped ones. TLC stops comparing
    /// model values of two types, and an untyped one beside a typed one is refused with them
    Model(Option<char>),
}

impl ScalarKind {
    /// The kind of `v`, None where it is no scalar
    fn of(v: &CV) -> Option<Self> {
        Some(match v {
            CV::Int(_) => ScalarKind::Int,
            CV::Bool(_) => ScalarKind::Bool,
            CV::Str(_) => ScalarKind::Str,
            CV::Model(m) => ScalarKind::Model(model_type(m)),
            _ => return None,
        })
    }
}

/// The kind every scalar of one graph shares, fixed by the first one read. A record, function,
/// tuple or set as a node or endpoint, or scalars of two kinds, are refused: whether TLC stops
/// comparing them depends on its intern order, the direction of each comparison and how it
/// normalizes the values inside, which the generator does not model
#[derive(Default)]
struct GraphScalars(Option<ScalarKind>);

impl GraphScalars {
    /// Reads `v`, a node or an endpoint of the graph `what` names
    fn read(&mut self, v: &CV, what: impl Fn() -> String) -> R<()> {
        let Some(kind) = ScalarKind::of(v) else {
            return Err(format!(
                "UndirectedGraphs!ConnectedComponents of {}, whose {v} is no integer, Boolean, string or model value",
                what()
            ).into());
        };
        match self.0 {
            Some(k) if k != kind => Err(format!(
                "UndirectedGraphs!ConnectedComponents of {}, whose {v} is another kind of value than its other nodes and endpoints",
                what()
            ).into()),
            _ => {
                self.0 = Some(kind);
                Ok(())
            }
        }
    }
}

/// The nodes of a graph TLC's UndirectedGraphs override reads, all scalars of one kind
pub struct UndirectedNodes {
    /// The nodes, in the generator's order
    pub list: Vec<CV>,
    /// The kind the nodes share, None for no nodes
    kind: GraphScalars,
}

/// What TLC's UndirectedGraphs override makes of one element of a graph's edge set
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UndirectedEdge {
    /// No edge: no set of one or two elements, or one with an endpoint that is no node
    Skipped,
    /// An edge between the nodes at these positions of `UndirectedNodes::list`, the same one
    /// twice for a self-loop
    Joins(usize, usize),
}

impl UndirectedNodes {
    /// The nodes `nodes`, refused unless all are scalars of one kind
    pub fn new(nodes: Vec<CV>) -> R<Self> {
        let mut kind = GraphScalars::default();
        for n in &nodes {
            kind.read(n, || format!("the nodes {}", CV::Set(nodes.clone())))?;
        }
        Ok(UndirectedNodes { list: nodes, kind })
    }

    /// What each of `edges` adds, as TLC's override reads it: a set of two nodes, or of one
    /// for a self-loop; any other value adds no edge. TLC sorts the edges together and each
    /// edge, so the generator answers only where every edge is a set of scalars of the nodes'
    /// kind or every edge is such a scalar, which no sort and no lookup stops on, and refuses
    /// any other edges, whatever a state may hold of them
    pub fn edges(&self, edges: &[CV]) -> R<Vec<UndirectedEdge>> {
        let what = || format!("the edges {}", CV::Set(edges.to_vec()));
        let mut kind = GraphScalars(self.kind.0);
        let sets = edges.iter().filter(|e| matches!(e, CV::Set(_))).count();
        if sets != 0 && sets != edges.len() {
            return Err(format!(
                "UndirectedGraphs!ConnectedComponents of {}, which mix sets and other values",
                what()
            )
            .into());
        }
        let position = |x: &CV| self.list.iter().position(|n| n == x);
        edges
            .iter()
            .map(|e| {
                let CV::Set(xs) = e else {
                    kind.read(e, what)?;
                    return Ok(UndirectedEdge::Skipped);
                };
                for x in xs {
                    kind.read(x, what)?;
                }
                let joins = |a: &CV, b: &CV| match (position(a), position(b)) {
                    (Some(i), Some(j)) => UndirectedEdge::Joins(i, j),
                    _ => UndirectedEdge::Skipped,
                };
                Ok(match xs.as_slice() {
                    [a] => joins(a, a),
                    [a, b] => joins(a, b),
                    _ => UndirectedEdge::Skipped,
                })
            })
            .collect()
    }
}

/// `UndirectedGraphs!ConnectedComponents(g)` on a constant graph, as TLC's Java override
/// computes it, where the definition ranges over the infinite `Seq(S)`: the nodes joined by
/// the edges whose endpoints are both nodes, as a set of sets. A graph TLC would stop on, as
/// one that is no record or whose node or edge field is no set it can list, is refused, as is
/// one whose nodes and endpoints are not all scalars of one kind (`UndirectedNodes`). TLC reads
/// the graph with `toRcd`, which stops on a function with any key that is no string
pub fn connected_components(g: &CV) -> R<CV> {
    let Some(fields) = g.record_fields() else {
        return Err(
            format!("UndirectedGraphs!ConnectedComponents of {g}, which is no record").into(),
        );
    };
    let field = |name: &str| {
        fields
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.elems())
            .ok_or_else(|| {
                format!("UndirectedGraphs!ConnectedComponents of {g}, which has no {name} field")
            })?
    };
    let nodes = UndirectedNodes::new(field("node")?)?;
    let edges = nodes.edges(&field("edge")?)?;
    // each node's representative, joined along every edge between nodes
    let mut rep: Vec<usize> = (0..nodes.list.len()).collect();
    fn find(rep: &mut [usize], i: usize) -> usize {
        let mut r = i;
        while rep[r] != r {
            r = rep[r];
        }
        rep[i] = r;
        r
    }
    for e in edges {
        if let UndirectedEdge::Joins(i, j) = e {
            let (ri, rj) = (find(&mut rep, i), find(&mut rep, j));
            rep[rj] = ri;
        }
    }
    let mut comps: BTreeMap<usize, Vec<CV>> = BTreeMap::new();
    for (i, n) in nodes.list.iter().enumerate() {
        let r = find(&mut rep, i);
        comps.entry(r).or_default().push(n.clone());
    }
    Ok(CV::listed(comps.into_values().map(CV::listed).collect()))
}

/// `Permutations(s)`: every bijection on a constant finite set, listed for at most
/// `LISTED_PERMUTATIONS` elements and held as `Permutations(s)` past that, so membership and
/// `Cardinality` need no listing
pub fn permutations(s: &CV, order: &TlcOrder) -> R<CV> {
    s.check_union_enumeration()?;
    if s.tlc_enumerable_class() == crate::cv::TlcEnumerableClass::NonEnumerable {
        return Err(s.argument_error("Permutations expects a finite set".into()));
    }
    let xs = s.elems()?;
    if crate::stage::sort_stops(&xs, order) {
        return Err(crate::cv::eval_error(format!(
            "Permutations of {s}, whose members TLC cannot compare"
        )));
    }
    if xs.len() > LISTED_PERMUTATIONS {
        return Ok(tracker.describe(Sym::Perms(CV::Set(xs))));
    }
    let mut perms: Vec<Vec<usize>> = vec![vec![]];
    for _ in 0..xs.len() {
        let mut next = Vec::new();
        for p in &perms {
            for i in (0..xs.len()).filter(|i| !p.contains(i)) {
                next.push([p.clone(), vec![i]].concat());
            }
        }
        perms = next;
    }
    Ok(CV::set(
        tracker,
        perms
            .into_iter()
            .map(|p| {
                CV::fun(
                    xs.iter()
                        .cloned()
                        .zip(p.into_iter().map(|i| xs[i].clone()))
                        .collect(),
                )
            })
            .collect(),
    ))
}

/// `TLCGet("action")` outside any action, as at startup and in the ASSUMEs: TLC's record for
/// an action it does not know (`Action.UNKNOWN`)
fn unnamed_action(order: &TlcOrder) -> CV {
    let location = ["beginLine", "beginColumn", "endLine", "endColumn"]
        .into_iter()
        .map(|f| (f.to_string(), CV::Int(0)))
        .chain([(
            "module".to_string(),
            order.string("--TLA+ BUILTINS--".into()),
        )])
        .collect();
    order.record(vec![
        ("name".into(), order.string("UnnamedAction".into())),
        ("location".into(), order.record(location)),
    ])
}

/// The most elements a set may have for `Permutations` of it to be listed (8! = 40,320)
pub const LISTED_PERMUTATIONS: usize = 8;

/// `SortSeq(s, Op)` as TLC's Java computes it: an insertion sort that moves each element
/// before its predecessor while `less(element, predecessor)` holds
pub fn sort_seq(xs: Vec<CV>, mut less: impl FnMut(&CV, &CV) -> R<bool>) -> R<CV> {
    let mut out: Vec<CV> = Vec::with_capacity(xs.len());
    for x in xs {
        let mut j = out.len();
        while j > 0 && less(&x, &out[j - 1])? {
            j -= 1;
        }
        out.insert(j, x);
    }
    Ok(CV::Tup(out))
}

/// TLC's `enumBound`: TLC lists a set of functions, records or tuples it writes when it has
/// fewer members than this, and writes it as an expression otherwise
const TLC_ENUM_BOUND: u64 = 2000;

/// Raises the errors TLC's `ToString` raises writing `v`, and refuses a set TLC would write as
/// an expression, which [`write_tlc`] lists: TLC lists a set it holds described only when it
/// is small, and fails where counting or listing it fails
fn check_strict_string(v: &CV) -> R<()> {
    let members = |v: &CV| v.elems()?.iter().try_for_each(check_strict_string);
    let as_written = || -> R<()> {
        Err(
            "ToString of a large set of functions, records, tuples or subsets, which TLC writes as an expression the generator does not reproduce"
                .into(),
        )
    };
    let sym = match v {
        CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_) => return Ok(()),
        // the generator lists SUBSET S for a small S, which TLC writes as SUBSET S from 7
        // members on
        CV::Set(_)
            if v.powerset_base()
                .is_some_and(|b| b.len() as u64 >= TLC_LISTED_SUBSET_BASE) =>
        {
            return as_written();
        }
        CV::Tup(xs) | CV::Set(xs) => return xs.iter().try_for_each(check_strict_string),
        CV::Rec(fs) | CV::ReplayRecord(fs) => {
            return fs.iter().try_for_each(|(_, x)| check_strict_string(x));
        }
        CV::Fun(kv) => {
            return kv.iter().try_for_each(|(k, x)| {
                check_strict_string(k)?;
                check_strict_string(x)
            });
        }
        CV::Sym(sym) => sym,
    };
    let product_len = |parts: &mut dyn Iterator<Item = &CV>| -> R<u64> {
        let mut n = 1u64;
        for s in parts {
            let k = s.tlc_size()?;
            if k == 0 {
                return Ok(0);
            }
            if n <= i32::MAX as u64 {
                n *= k;
            }
        }
        Ok(n)
    };
    match &**sym {
        // TLC's AnySet.toString writes "ANY" without enumerating, like Nat, Int and STRING
        Sym::Nat | Sym::Int | Sym::Str | Sym::Any | Sym::Interval(..) => Ok(()),
        Sym::Seq(e) => check_strict_string(e),
        // TLC lists a union or difference to write it, which fails on an infinite side
        Sym::Cup(xs) | Sym::Union(xs) => {
            for x in xs {
                if x.is_finite_shape() != Some(true) {
                    return Err(eval_error(format!(
                        "Attempted to enumerate {v}, which TLC cannot list, to compute ToString"
                    )));
                }
            }
            members(v)
        }
        Sym::Diff(..) => Err(eval_error(format!(
            "Attempted to enumerate {v}, which TLC cannot list, to compute ToString"
        ))),
        Sym::Perms(_) => members(v),
        // TLC lists a lazy set to write it, which fails past -maxSetSize
        Sym::Unlisted(_) => {
            Err(format!("ToString of {v}, which TLC lists past -maxSetSize to write").into())
        }
        Sym::Subset(b) => {
            if b.tlc_size()? < TLC_LISTED_SUBSET_BASE {
                members(v)
            } else {
                as_written()
            }
        }
        Sym::FuncSet(d, c) => {
            // TLC's count, which stops multiplying past 32 bits rather than failing
            let n = if d.tlc_is_empty()? {
                1
            } else {
                let (dn, cn) = (d.tlc_size()?, c.tlc_size()?);
                if cn <= 1 {
                    cn
                } else {
                    let mut n = 1u64;
                    for _ in 0..dn {
                        if n > i32::MAX as u64 {
                            break;
                        }
                        n *= cn;
                    }
                    n
                }
            };
            if n < TLC_ENUM_BOUND {
                members(v)
            } else {
                as_written()
            }
        }
        Sym::RecSet(fs) => {
            if product_len(&mut fs.iter().map(|(_, s)| s))? < TLC_ENUM_BOUND {
                members(v)
            } else {
                as_written()
            }
        }
        Sym::Product(ss) => {
            if product_len(&mut ss.iter())? < TLC_ENUM_BOUND {
                members(v)
            } else {
                as_written()
            }
        }
    }
}

/// `v` as TLC prints it normalized: a `CV` lists its names in TLC's order, so only a value
/// TLC holds unnormalized (`to_tlc_string_in` with a `Printer`) prints otherwise
pub fn to_tlc_string(v: &CV) -> String {
    to_tlc_string_in(v, None, HeldFields::NORMALIZED)
}

/// `v`, held as `held`, as TLC writes it, with sets, records and functions in TLC's order
/// `ord` where it is known: TLC normalizes a set before it prints it, and orders strings,
/// field names and model values by when it first saw them, but prints a record it has not
/// normalized in the order it was built (`HeldFields`)
pub fn to_tlc_string_in(v: &CV, ord: Option<&Printer>, held: &HeldFields) -> String {
    let mut s = String::new();
    write_tlc(&mut s, v, ord, held);
    s
}

/// The Java class before an equal tuple or record and function share a representation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeldClass {
    /// A tuple, record or scalar
    Plain,
    /// A function, even when printed as a record or tuple
    Function,
    /// The class depends on evaluation
    Unknown,
}

/// How TLC holds the records in a value it prints or writes without normalizing it
/// (`ToString`, `IOEnvExec`'s variables and the Json writers, but not the CSV writers, which
/// deep-normalize their argument): TLC builds a record with its fields in the
/// order its constructor writes them and keeps that order until it normalizes the record,
/// as comparing, fingerprinting or deep-normalizing it does (`RecordValue.normalize`),
/// which sorts them by when TLC interned each name. A `CV` keeps only the normalized order,
/// so the caller tells how TLC holds the value from where it comes from
#[derive(Clone, Debug, PartialEq)]
pub enum HeldFields {
    /// Every record in it normalized, as in a constant definition TLC computed at startup
    /// (`SpecProcessor.evalConstantDefn`) and in what `Print` deep-normalizes
    Normalized,
    /// A record a constructor builds right there, its fields as written, each held as given
    Record(Vec<(String, HeldFields)>),
    /// A tuple built right there, each element held as given
    Tuple(Vec<HeldFields>),
    /// A function TLC holds as one (`FcnRcdValue` or `FcnLambdaValue`), as a function
    /// constructor, `:>`, `@@` or an EXCEPT of one builds it: its `toRcd` normalizes it,
    /// but it is not known whether TLC holds the function itself normalized
    Function,
    /// Not known, so a record some constructor builds with its fields out of TLC's order
    /// may be held either way
    Unknown,
}

impl HeldFields {
    pub const NORMALIZED: &'static HeldFields = &HeldFields::Normalized;
    pub const UNKNOWN: &'static HeldFields = &HeldFields::Unknown;

    /// How field `name` of a record held as this is held
    fn field(&self, name: &str) -> &HeldFields {
        match self {
            HeldFields::Normalized => HeldFields::NORMALIZED,
            HeldFields::Record(fs) => fs
                .iter()
                .find(|(n, _)| n == name)
                .map_or(HeldFields::UNKNOWN, |(_, h)| h),
            HeldFields::Tuple(_) | HeldFields::Function | HeldFields::Unknown => {
                HeldFields::UNKNOWN
            }
        }
    }

    /// How element `i` (0-based) of a tuple held as this is held
    pub fn elem(&self, i: usize) -> &HeldFields {
        match self {
            HeldFields::Normalized => HeldFields::NORMALIZED,
            HeldFields::Tuple(xs) => xs.get(i).unwrap_or(HeldFields::UNKNOWN),
            HeldFields::Record(_) | HeldFields::Function | HeldFields::Unknown => {
                HeldFields::UNKNOWN
            }
        }
    }

    /// How a member of a set, or a key or value of a function, held as this is held: a set
    /// TLC normalizes compares its members, normalizing some but not all of their records
    fn member(&self) -> &HeldFields {
        match self {
            HeldFields::Normalized => HeldFields::NORMALIZED,
            HeldFields::Record(_)
            | HeldFields::Tuple(_)
            | HeldFields::Function
            | HeldFields::Unknown => HeldFields::UNKNOWN,
        }
    }
}

/// How TLC orders what it prints: the model's order of names, the records its Java built,
/// which keep the Java's order of their fields, and the records built out of that order
pub struct Printer<'a> {
    order: &'a TlcOrder,
    /// Each record TLC's Java built, with its fields as the Java lists them
    java: &'a [(CV, Vec<String>)],
    /// The field names of each record built out of TLC's order (`Builtins::note_built`)
    unsorted: &'a BTreeSet<Vec<String>>,
    /// The fields of the first record printed whose order TLC may hold either way
    unknown: RefCell<Option<Vec<String>>>,
}

impl Printer<'_> {
    /// Record `v`'s fields `fs`, held as `held`, in the order TLC prints them: as built for
    /// a record built right there, as the Java listed them for one the Java built, else in
    /// TLC's order of names, which `fs` keeps. A record no constructor builds out of that
    /// order is held in it either way; any other record not known normalized is noted as
    /// one whose order is not known
    fn fields(&self, v: &CV, fs: &[(String, CV)], held: &HeldFields) -> Vec<(String, CV)> {
        match held {
            HeldFields::Normalized => return fs.to_vec(),
            HeldFields::Record(written)
                if written.len() == fs.len()
                    && written.iter().all(|(n, _)| fs.iter().any(|(f, _)| f == n)) =>
            {
                return written
                    .iter()
                    .filter_map(|(n, _)| fs.iter().find(|(f, _)| f == n).cloned())
                    .collect();
            }
            // a function `toFcnRcd` passes on as held, as `ToString` and the Json writers
            // read it, is held in an order not known, as any other value
            HeldFields::Record(_)
            | HeldFields::Tuple(_)
            | HeldFields::Function
            | HeldFields::Unknown => {}
        }
        if let Some((_, java)) = self.java.iter().find(|(x, _)| x == v) {
            return java
                .iter()
                .filter_map(|n| fs.iter().find(|(f, _)| f == n).cloned())
                .collect();
        }
        let mut names: Vec<String> = fs.iter().map(|(n, _)| n.clone()).collect();
        names.sort();
        if self.unsorted.contains(&names) {
            self.unknown.borrow_mut().get_or_insert(names);
        }
        fs.to_vec()
    }
}

fn write_tlc(o: &mut String, v: &CV, ord: Option<&Printer>, held: &HeldFields) {
    match v {
        CV::Bool(b) => o.push_str(if *b { "TRUE" } else { "FALSE" }),
        CV::Int(i) => {
            let _ = write!(o, "{i}");
        }
        CV::Str(s) => warpspec_value::write_str_lit(o, s),
        CV::Model(m) => o.push_str(m),
        CV::Tup(xs) => {
            o.push_str("<<");
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                write_tlc(o, x, ord, held.elem(i));
            }
            o.push_str(">>");
        }
        CV::Set(xs) => {
            let member = held.member();
            let sorted = ord.and_then(|t| t.order.sort(xs));
            o.push('{');
            for (i, x) in sorted.as_deref().unwrap_or(xs).iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                write_tlc(o, x, ord, member);
            }
            o.push('}');
        }
        CV::Rec(fs) | CV::ReplayRecord(fs) => {
            let fs = record_in_order(v, &CV::field_text(fs), ord, held);
            o.push('[');
            for (i, (n, x)) in fs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                let _ = write!(o, "{n} |-> ");
                write_tlc(o, x, ord, held.field(n));
            }
            o.push(']');
        }
        CV::Fun(kv) => {
            let member = held.member();
            let kv = ord
                .and_then(|t| t.order.sort_graph(kv.clone()))
                .unwrap_or_else(|| kv.clone());
            o.push('(');
            for (i, (k, x)) in kv.iter().enumerate() {
                if i > 0 {
                    o.push_str(" @@ ");
                }
                write_tlc(o, k, ord, member);
                o.push_str(" :> ");
                write_tlc(o, x, ord, member);
            }
            o.push(')');
        }
        // TLC lists a finite set it holds described, such as [S -> T], when it prints it
        CV::Sym(s) => match v.elems() {
            Ok(xs) => write_tlc(o, &CV::Set(xs), ord, held),
            Err(_) => write_sym(o, s, ord, held.member()),
        },
    }
}

/// Record `v`'s fields `fs`, held as `held`, in the order TLC prints them (`Printer::fields`),
/// or as held (by name) without a `Printer`
fn record_in_order(
    v: &CV,
    fs: &[(String, CV)],
    ord: Option<&Printer>,
    held: &HeldFields,
) -> Vec<(String, CV)> {
    if let CV::Rec(rec) | CV::ReplayRecord(rec) = v
        && rec.observed()
    {
        return rec
            .printed()
            .map(|(k, v)| (k.to_string(), v.clone()))
            .collect();
    }
    match ord {
        Some(p) => p.fields(v, fs, held),
        None => fs.to_vec(),
    }
}

/// The fields of a record the spec built in TLC's order, which an operator that lists them
/// in that order needs to know: a name the table lacks is one the spec computed
fn in_tlc_order(fs: &[(String, CV)], ord: &TlcOrder, op: &str) -> R<Vec<(String, CV)>> {
    let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
    let ix = ord.fields(&names).ok_or_else(|| {
        format!(
            "{op} of a record with several field names whose TLC order the generator does not know"
        )
    })?;
    Ok(ix.into_iter().map(|i| fs[i].clone()).collect())
}

/// A described set as TLC prints it, each value in it held as `held`
fn write_sym(o: &mut String, s: &Sym, ord: Option<&Printer>, held: &HeldFields) {
    let join = |o: &mut String, xs: &[CV], sep: &str| {
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                o.push_str(sep);
            }
            write_tlc(o, x, ord, held);
        }
    };
    match s {
        Sym::Nat => o.push_str("Nat"),
        Sym::Any => o.push_str("ANY"),
        Sym::Int => o.push_str("Int"),
        Sym::Str => o.push_str("STRING"),
        Sym::Seq(e) => {
            o.push_str("Seq(");
            write_tlc(o, e, ord, held);
            o.push(')');
        }
        Sym::FuncSet(d, c) => {
            o.push('[');
            write_tlc(o, d, ord, held);
            o.push_str(" -> ");
            write_tlc(o, c, ord, held);
            o.push(']');
        }
        Sym::Subset(b) => {
            o.push_str("SUBSET ");
            write_tlc(o, b, ord, held);
        }
        Sym::RecSet(fs) => {
            o.push('[');
            for (i, (n, x)) in fs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                let _ = write!(o, "{n} : ");
                write_tlc(o, x, ord, held);
            }
            o.push(']');
        }
        Sym::Product(xs) => join(o, xs, " \\X "),
        Sym::Cup(xs) => join(o, xs, " \\cup "),
        Sym::Union(xs) => {
            o.push_str("UNION {");
            join(o, xs, ", ");
            o.push('}');
        }
        Sym::Unlisted(x) => write_tlc(o, x, ord, held),
        Sym::Diff(a, b) => {
            write_tlc(o, a, ord, held);
            o.push_str(" \\ ");
            write_tlc(o, b, ord, held);
        }
        Sym::Perms(b) => {
            o.push_str("Permutations(");
            write_tlc(o, b, ord, held);
            o.push(')');
        }
        Sym::Interval(lo, hi) if hi < lo => o.push_str("{}"),
        Sym::Interval(lo, hi) => {
            let _ = write!(o, "{lo}..{hi}");
        }
    }
}

/// JSON text, as Gson writes it compactly
pub struct Json(pub String);

/// One of the Json module's writers (`json_node`, `json_array`, `json_object`)
type JsonWriter = fn(&CV, Option<&Printer>, &HeldFields) -> R<Json>;

fn json_string(o: &mut String, s: &str) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\u{8}' => o.push_str("\\b"),
            '\u{c}' => o.push_str("\\f"),
            // Gson escapes the JavaScript line terminators too
            '\u{2028}' | '\u{2029}' => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
}

/// `v`, held as `held`, as the Json module's `getNode` converts it: records and functions as
/// objects (a function on 1..n as an array), sequences and sets as arrays, model values as
/// strings, each set, record and function in the order TLC lists it (`Printer`)
fn json_node(v: &CV, ord: Option<&Printer>, held: &HeldFields) -> R<Json> {
    let mut o = String::new();
    write_json(&mut o, v, ord, held)?;
    Ok(Json(o))
}

/// The members of set `v` in the order TLC lists them, where it is known
fn json_members(v: &CV, ord: Option<&Printer>) -> R<Vec<CV>> {
    let xs = v.elems()?;
    Ok(ord.and_then(|p| p.order.sort(&xs)).unwrap_or(xs))
}

fn write_json(o: &mut String, v: &CV, ord: Option<&Printer>, held: &HeldFields) -> R<()> {
    match v {
        CV::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
        CV::Int(i) => {
            let _ = write!(o, "{i}");
        }
        CV::Str(s) | CV::Model(s) => json_string(o, s),
        CV::Tup(xs) => write_json_array(o, xs, ord, held, true)?,
        CV::Set(_) | CV::Sym(_) => write_json_array(o, &json_members(v, ord)?, ord, held, false)?,
        CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_) => write_json_object(o, v, ord, held)?,
    }
    Ok(())
}

/// The values `xs` as a JSON array: a tuple's elements (`tuple`) or a set's members, of a
/// value held as `held`
fn write_json_array(
    o: &mut String,
    xs: &[CV],
    ord: Option<&Printer>,
    held: &HeldFields,
    tuple: bool,
) -> R<()> {
    o.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        let h = if tuple { held.elem(i) } else { held.member() };
        write_json(o, x, ord, h)?;
    }
    o.push(']');
    Ok(())
}

/// A record or function, held as `held`, as a JSON object: a key that is not a string is
/// written as TLC prints it, and a tuple's keys are its 0-based positions, as
/// `getObjectNode` writes them. A record's fields come in the order TLC holds them
/// (`record_in_order`)
fn write_json_object(o: &mut String, v: &CV, ord: Option<&Printer>, held: &HeldFields) -> R<()> {
    let pairs: Vec<(String, CV, &HeldFields)> = match v {
        CV::Rec(fs) | CV::ReplayRecord(fs) => record_in_order(v, &CV::field_text(fs), ord, held)
            .into_iter()
            .map(|(n, x)| {
                let h = held.field(&n);
                (n, x, h)
            })
            .collect(),
        CV::Tup(xs) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| (i.to_string(), x.clone(), held.elem(i)))
            .collect(),
        CV::Fun(kv) => ord
            .and_then(|p| p.order.sort_graph(kv.clone()))
            .unwrap_or_else(|| kv.clone())
            .into_iter()
            .map(|(k, x)| {
                let key = match k {
                    CV::Str(s) => s.into_text(),
                    k => to_tlc_string_in(&k, ord, held.member()),
                };
                (key, x, held.member())
            })
            .collect(),
        _ => return Err(eval_error(format!("{v} as a JSON object"))),
    };
    o.push('{');
    for (i, (k, x, h)) in pairs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        json_string(o, k);
        o.push(':');
        write_json(o, x, ord, h)?;
    }
    o.push('}');
    Ok(())
}

// getArrayNode falls back to getObjectNode for a function on string keys.
// A RecordValue with the same graph fails the cast
fn array_writer(v: &CV, class: Option<&HeldClass>) -> R<JsonWriter> {
    match (v, class) {
        (CV::Rec(_) | CV::ReplayRecord(_), Some(HeldClass::Function)) => Ok(json_object),
        (CV::Rec(_) | CV::ReplayRecord(_), Some(HeldClass::Unknown) | None) => {
            Err("ToJsonArray of a value whose Java class is unknown".into())
        }
        _ => Ok(json_array),
    }
}

// a function on 1..n becomes a JSON array, a tuple an object keyed from zero
fn object_writer(v: &CV, class: Option<&HeldClass>) -> R<JsonWriter> {
    match (v, class) {
        (CV::Tup(_), Some(HeldClass::Function)) => Ok(json_node),
        (CV::Tup(_), Some(HeldClass::Unknown) | None) => {
            Err("ToJsonObject of a value whose Java class is unknown".into())
        }
        _ => Ok(json_object),
    }
}

fn json_array(v: &CV, ord: Option<&Printer>, held: &HeldFields) -> R<Json> {
    let mut o = String::new();
    match v {
        CV::Tup(xs) => write_json_array(&mut o, xs, ord, held, true)?,
        CV::Set(_) | CV::Sym(_) => {
            write_json_array(&mut o, &json_members(v, ord)?, ord, held, false)?
        }
        // a function that is not a sequence is an object, as `getArrayNode` falls back to;
        // a record it cannot convert
        CV::Fun(_) => write_json_object(&mut o, v, ord, held)?,
        _ => return Err(eval_error(format!("ToJsonArray of {v}"))),
    }
    Ok(Json(o))
}

fn json_object(v: &CV, ord: Option<&Printer>, held: &HeldFields) -> R<Json> {
    let mut o = String::new();
    write_json_object(&mut o, v, ord, held)?;
    Ok(Json(o))
}

/// A JSON value as the Json module reads it: arrays as sequences, objects as records,
/// numbers as 32-bit integers (see [`gson_int`])
fn from_json(order: &TlcOrder, j: &serde_json::Value, mode: RecordMode<'_>) -> R<CV> {
    use serde_json::Value as J;
    // Json.getValue interns each key before reading its value, in file order
    let string = |s: &str| -> R<crate::cv::Name> {
        if let RecordMode::Startup(_, order) = mode {
            order.intern(s, crate::cv::MadeAt::Startup)?;
        }
        Ok(order.name(s.to_owned()))
    };
    Ok(match j {
        J::Array(xs) => CV::Tup(
            xs.iter()
                .map(|x| from_json(order, x, mode))
                .collect::<R<_>>()?,
        ),
        J::Object(m) => {
            return CV::input_record(
                m.iter()
                    .map(|(k, v)| Ok((string(k)?, from_json(order, v, mode)?)))
                    .collect::<R<_>>()?,
                mode,
            );
        }
        J::Bool(b) => CV::Bool(*b),
        J::String(s) => CV::Str(string(s)?),
        J::Number(n) => CV::Int(gson_int(n)),
        J::Null => return Err(eval_error("JSON null has no TLA+ value".into())),
    })
}

/// A JSON number as Gson's `getAsInt` reads it: an integer narrowed to its low 32 bits, and
/// any other number's integer part narrowed the same way, so 1.9 is 1
fn gson_int(n: &serde_json::Number) -> i64 {
    if let Some(i) = n.as_i64() {
        return i64::from(i as i32);
    }
    if let Some(u) = n.as_u64() {
        return i64::from(u as u32 as i32);
    }
    // the remainder keeps the low 32 bits of the integer part exactly
    let f = n.as_f64().unwrap_or(0.0).trunc() % 4_294_967_296.0;
    i64::from(f as i64 as i32)
}

/// Java's `String.format(template, params)` for the string parameters CSVWrite passes:
/// `%[index$][flags][width][.precision]conversion`, where `index` is a position or `<` for
/// the last one used. A string takes `s`, `b` (true) and `h` (its hash in hex), each
/// upper-cased as `S`, `B` and `H`, with only the `-` flag; `%%` and `%n` take none. Any
/// other conversion, or a flag a string cannot take, fails with the message Java's does
fn java_format(template: &str, params: &[String]) -> R<String> {
    let fail = |m: String| eval_error(format!("CSVWrite: {m}"));
    let mut out = String::new();
    let mut next = 0usize;
    let mut last: Option<usize> = None;
    let cs: Vec<char> = template.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        if cs[i] != '%' {
            out.push(cs[i]);
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        let digits = |i: &mut usize| {
            let from = *i;
            while *i < cs.len() && cs[*i].is_ascii_digit() {
                *i += 1;
            }
            cs[from..*i].iter().collect::<String>()
        };
        // an explicit index is digits followed by `$`; otherwise the digits are flags and width
        let mut index = None;
        let save = i;
        let d = digits(&mut i);
        if !d.is_empty() && cs.get(i) == Some(&'$') {
            i += 1;
            index = Some(d);
        } else {
            i = save;
        }
        let mut flags = String::new();
        while let Some(&f) = cs.get(i).filter(|f| "-#+ 0,(<".contains(**f)) {
            if flags.contains(f) {
                return Err(fail(format!("Flags = '{f}'")));
            }
            flags.push(f);
            i += 1;
        }
        let width = digits(&mut i);
        let precision = if cs.get(i) == Some(&'.') {
            i += 1;
            Some(digits(&mut i))
        } else {
            None
        };
        let Some(&conv) = cs.get(i) else {
            return Err(fail(format!(
                "Format specifier '{}'",
                cs[start..].iter().collect::<String>()
            )));
        };
        i += 1;
        let spec: String = cs[start..i].iter().collect();
        // Java reads both as an int, and a width it would pad to gigabytes is refused here
        // rather than allocated
        const MAX_PAD: usize = 1 << 20;
        let bounded = |n: &str| -> R<usize> {
            match n.parse::<i32>() {
                Ok(v) if (v as usize) <= MAX_PAD => Ok(v as usize),
                Ok(_) => Err(fail(format!(
                    "width or precision {n} is past the {MAX_PAD} the generator writes"
                ))),
                Err(_) => Err(fail(n.to_string())),
            }
        };
        let width = if width.is_empty() {
            None
        } else {
            Some(bounded(&width)?)
        };
        let precision = match precision {
            // `%.s` names no precision, so Java reads the `.` as the conversion
            Some(p) if p.is_empty() => return Err(fail("Conversion = '.'".into())),
            Some(p) => Some(bounded(&p)?),
            None => None,
        };
        let left = flags.contains('-');
        if left && width.is_none() {
            return Err(fail(spec));
        }
        let pad = |text: String| match width {
            Some(w) if text.chars().count() < w => {
                let fill = " ".repeat(w - text.chars().count());
                if left { text + &fill } else { fill + &text }
            }
            _ => text,
        };
        match conv {
            '%' | 'n' => {
                if let Some(f) = flags.chars().find(|f| *f != '-') {
                    return Err(fail(format!("Flags = '{f}'")));
                }
                if let Some(p) = precision {
                    return Err(fail(p.to_string()));
                }
                if conv == 'n' {
                    if let Some(w) = width {
                        return Err(fail(w.to_string()));
                    }
                    out.push_str(if cfg!(windows) { "\r\n" } else { "\n" });
                } else {
                    out.push_str(&pad("%".into()));
                }
            }
            's' | 'S' | 'b' | 'B' | 'h' | 'H' => {
                // `#` needs a Formattable, which no string is
                if let Some(f) = flags.chars().find(|f| !"-<".contains(*f)) {
                    return Err(fail(format!("Conversion = {conv}, Flags = {f}")));
                }
                let at = if flags.contains('<') {
                    last
                } else if let Some(n) = &index {
                    n.parse::<usize>().ok().and_then(|n| n.checked_sub(1))
                } else {
                    next += 1;
                    Some(next - 1)
                };
                let Some(p) = at.and_then(|a| params.get(a)) else {
                    return Err(fail(format!("Format specifier '{spec}'")));
                };
                last = at;
                let text = match conv.to_ascii_lowercase() {
                    's' => p.clone(),
                    'b' => "true".into(),
                    _ => {
                        let h = p
                            .encode_utf16()
                            .fold(0i32, |h, u| h.wrapping_mul(31).wrapping_add(i32::from(u)));
                        format!("{:x}", h as u32)
                    }
                };
                let text = match precision {
                    Some(n) => text.chars().take(n).collect(),
                    None => text,
                };
                let text = if conv.is_ascii_uppercase() {
                    text.to_uppercase()
                } else {
                    text
                };
                out.push_str(&pad(text));
            }
            'c' | 'C' | 'd' | 'o' | 'x' | 'X' | 'e' | 'E' | 'f' | 'g' | 'G' | 'a' | 'A' | 't'
            | 'T' => return Err(fail(format!("{conv} != java.lang.String"))),
            c => return Err(fail(format!("Conversion = '{c}'"))),
        }
    }
    Ok(out)
}

/// A byte string as the sequence of its bytes, each 0..255, as ToCBOR gives it
fn bytes_tuple(bytes: Vec<u8>) -> CV {
    CV::Tup(bytes.into_iter().map(|b| CV::Int(b.into())).collect())
}

/// Unranks the `idx`-th element (0-based) of finite constant set `s` without enumerating it.
fn unrank_cv(order: &TlcOrder, s: &CV, idx: u128) -> R<CV> {
    match s {
        CV::Set(xs) => Ok(xs[idx as usize].clone()),
        CV::Sym(sym) => match &**sym {
            Sym::Interval(lo, _) => Ok(CV::Int((*lo as i128 + idx as i128) as i64)),
            Sym::Product(ss) => {
                let mut rem = idx;
                let mut out = Vec::with_capacity(ss.len());
                for comp in ss {
                    let c = comp.count().ok_or_else(|| {
                        format!("RandomSubset: component {comp} too large to unrank")
                    })?;
                    let sub = rem % c;
                    rem /= c;
                    out.push(unrank_cv(order, comp, sub)?);
                }
                Ok(CV::Tup(out))
            }
            Sym::FuncSet(dom, rng) => {
                let keys = dom.elems()?;
                if keys.is_empty() {
                    return Ok(CV::Tup(Vec::new()));
                }
                let c_rng = rng
                    .count()
                    .ok_or_else(|| format!("RandomSubset: codomain {rng} too large to unrank"))?;
                let mut rem = idx;
                let mut kv = Vec::with_capacity(keys.len());
                for k in keys {
                    let sub = rem % c_rng;
                    rem /= c_rng;
                    kv.push((k, unrank_cv(order, rng, sub)?));
                }
                Ok(CV::fun(kv))
            }
            Sym::RecSet(fs) => {
                let mut rem = idx;
                let mut out = Vec::with_capacity(fs.len());
                for (name, set) in fs {
                    let c = set
                        .count()
                        .ok_or_else(|| format!("RandomSubset: field {name} too large to unrank"))?;
                    let sub = rem % c;
                    rem /= c;
                    out.push((name.clone(), unrank_cv(order, set, sub)?));
                }
                order.try_record(out)
            }
            Sym::Subset(inner) => {
                let elems = inner.elems()?;
                let mut out = Vec::new();
                for (i, x) in elems.into_iter().enumerate() {
                    if (idx >> i) & 1 == 1 {
                        out.push(x);
                    }
                }
                Ok(CV::set(&sym.tracker, out))
            }
            _ => {
                let xs = s.elems()?;
                Ok(xs[idx as usize].clone())
            }
        },
        _ => Err(eval_error(format!(
            "RandomSubset of {s}, which is not a set"
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_missing_ticket_blocks_the_entire_batch_and_its_output() {
        use warpspec_abi::effect_gate::{
            EffectGateError, Finalizers, LiveExecutionPhase, LiveOwner, RunEnding, StartupOutcome,
        };

        let mut gate = EffectGate::new(AfterSearch::Reevaluates).unwrap();
        let owner = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.commit_startup(&owner, StartupOutcome::Evaluated)
            .unwrap();
        gate.finish(owner, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let mut post = gate.run_postcondition().unwrap();
        let mut pending = FinalizerWrites::default();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("new/result");
        let mut io = Io {
            printed: vec!["done".into()],
            writes: vec![Write {
                path,
                data: vec![1],
                append: false,
                mkdir: true,
            }],
            ..Io::default()
        };
        io.stage_post(&mut post, &mut pending, 0).unwrap();
        let _missing = post.authorize_write().unwrap();
        assert_eq!(
            post.authorize_process().unwrap_err(),
            EffectGateError::DeferredWritePending
        );
        gate.finish_postcondition(post).unwrap();
        assert_eq!(gate.search().prints().get(), 1);
        assert_eq!(gate.search().world_effects().get(), 2);
        let mut files = StartupFiles::default();
        assert!(pending.publish(&mut gate, &mut files).is_err());
        assert!(files.record().is_none());
        assert!(!dir.path().join("new").exists());
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Stopped {
                owner: LiveOwner::Compiled
            }
        );
        assert_eq!(gate.publish_output(), Err(EffectGateError::RunStopped));
    }

    /// A relative path resolves against the I/O directory's absolute form, so `..` from the
    /// default `.` names a file beside the working directory
    #[test]
    fn a_parent_path_from_the_default_directory_resolves() {
        let mut b = Builtins::new(Config::default(), TlcOrder::default());
        let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
        let p = b.path("../data.json", "JsonDeserialize").unwrap();
        assert_eq!(p, cwd.parent().unwrap().join("data.json"));
    }

    fn s(x: &str) -> CV {
        CV::Str(x.into())
    }

    #[test]
    fn to_string_follows_tlc() {
        let v = CV::Tup(vec![
            CV::Int(1),
            s("a\"b"),
            CV::set(&Default::default(), vec![CV::Int(2), CV::Int(1)]),
            CV::rec(vec![
                ("b".into(), CV::Bool(true)),
                ("a".into(), CV::Model("m".into())),
            ]),
            CV::fun(vec![(CV::Int(2), s("x")), (CV::Int(3), s("y"))]),
            CV::Tup(vec![]),
        ]);
        assert_eq!(
            to_tlc_string(&v),
            r#"<<1, "a\"b", {1, 2}, [a |-> m, b |-> TRUE], (2 :> "x" @@ 3 :> "y"), <<>>>>"#
        );
    }

    /// ConnectedComponents answers for a graph of scalars of one kind as TLC's override does,
    /// and refuses, never raising TLC's error, a graph with a record, function, tuple or set as
    /// a node or endpoint, or with scalars of two kinds
    #[test]
    fn connected_components_answers_only_one_scalar_kind() {
        let graph = |node: Vec<CV>, edge: Vec<CV>| {
            CV::rec(vec![
                ("node".into(), CV::set(&Default::default(), node)),
                ("edge".into(), CV::set(&Default::default(), edge)),
            ])
        };
        let ints = |xs: &[i64]| xs.iter().map(|&i| CV::Int(i)).collect::<Vec<_>>();
        let set = |xs: &[i64]| CV::set(&Default::default(), ints(xs));
        // a pair joins, a self-loop and sets of no or three elements add nothing, nor does an
        // endpoint outside the nodes
        let g = graph(
            ints(&[1, 2, 3, 4]),
            vec![
                set(&[1, 2]),
                set(&[3]),
                set(&[]),
                set(&[2, 3, 4]),
                set(&[4, 5]),
            ],
        );
        assert_eq!(
            connected_components(&g).unwrap(),
            CV::set(
                &Default::default(),
                vec![set(&[1, 2]), set(&[3]), set(&[4])]
            )
        );
        // edges that are no sets add nothing
        let g = graph(ints(&[1, 2]), ints(&[1]));
        assert_eq!(
            connected_components(&g).unwrap(),
            CV::set(&Default::default(), vec![set(&[1]), set(&[2])])
        );
        // strings and model values join as integers do
        let g = graph(
            vec![CV::Model("m1".into()), CV::Model("m2".into())],
            vec![CV::set(
                &Default::default(),
                vec![CV::Model("m1".into()), CV::Model("m2".into())],
            )],
        );
        assert_eq!(
            connected_components(&g).unwrap(),
            CV::set(
                &Default::default(),
                vec![CV::set(
                    &Default::default(),
                    vec![CV::Model("m1".into()), CV::Model("m2".into())]
                )]
            )
        );
        let refused = |g: CV| {
            let err = connected_components(&g).unwrap_err();
            assert!(!err.is_tlc_error(), "{err}");
        };
        let rec = |a: CV| CV::rec(vec![("a".into(), a)]);
        // a record node beside a tuple endpoint of another size
        refused(graph(
            vec![rec(CV::Int(1))],
            vec![CV::set(&Default::default(), vec![CV::Tup(ints(&[1, 2]))])],
        ));
        // a function node beside a function endpoint
        refused(graph(
            vec![CV::fun(vec![
                (CV::Int(2), CV::Int(2)),
                (CV::Int(4), CV::Int(4)),
            ])],
            vec![CV::set(
                &Default::default(),
                vec![CV::fun(vec![
                    (CV::Int(1), CV::Int(1)),
                    (CV::Model("m1".into()), CV::Int(1)),
                ])],
            )],
        ));
        // a set node, equal to its endpoint, TLC cannot normalize
        let mixed = CV::set(&Default::default(), vec![CV::Int(1), s("x")]);
        refused(graph(
            vec![mixed.clone()],
            vec![CV::set(&Default::default(), vec![mixed])],
        ));
        // scalars of two kinds, among the nodes, the endpoints, or the edges themselves
        refused(graph(vec![CV::Int(1), s("x")], vec![]));
        refused(graph(
            ints(&[1, 2]),
            vec![CV::set(&Default::default(), vec![CV::Model("m1".into())])],
        ));
        refused(graph(
            vec![],
            vec![set(&[1]), CV::set(&Default::default(), vec![s("x")])],
        ));
        refused(graph(ints(&[1, 2]), vec![set(&[1, 2]), CV::Int(3)]));
        // a compound node with no edges at all
        refused(graph(vec![rec(CV::Int(1))], vec![]));
        // model values of one type join; of two types, or typed beside untyped, are refused
        let m = |x: &str| CV::Model(x.into());
        assert_eq!(
            connected_components(&graph(
                vec![m("A_a"), m("A_b")],
                vec![CV::set(&Default::default(), vec![m("A_a"), m("A_b")])]
            ))
            .unwrap(),
            CV::set(
                &Default::default(),
                vec![CV::set(&Default::default(), vec![m("A_a"), m("A_b")])]
            )
        );
        refused(graph(vec![m("A_a"), m("B_a")], vec![]));
        refused(graph(
            vec![m("A_a")],
            vec![CV::set(&Default::default(), vec![m("B_a")])],
        ));
        refused(graph(vec![m("A_a")], vec![m("B_a")]));
        refused(graph(vec![m("m1"), m("A_a")], vec![]));
        // a graph function with a key that is no string, which TLC's `toRcd` stops on
        refused(CV::fun(vec![
            (s("node"), set(&[1, 2])),
            (s("edge"), CV::set(&Default::default(), vec![])),
            (m("m1"), CV::set(&Default::default(), vec![])),
        ]));
    }

    #[test]
    fn sort_seq_is_tlc_insertion_sort() {
        let xs = vec![CV::Int(3), CV::Int(1), CV::Int(2), CV::Int(1)];
        let lt = |a: &CV, b: &CV| Ok(a.as_int()? < b.as_int()?);
        assert_eq!(
            sort_seq(xs.clone(), lt).unwrap(),
            CV::Tup(vec![CV::Int(1), CV::Int(1), CV::Int(2), CV::Int(3)])
        );
        // with <=, an element moves past equal predecessors, so equal elements swap
        let tagged: Vec<CV> = [(1, "a"), (0, "b"), (1, "c")]
            .iter()
            .map(|(k, t)| CV::Tup(vec![CV::Int(*k), s(t)]))
            .collect();
        let le =
            |a: &CV, b: &CV| Ok(a.apply(&CV::Int(1))?.as_int()? <= b.apply(&CV::Int(1))?.as_int()?);
        let CV::Tup(out) = sort_seq(tagged, le).unwrap() else {
            panic!()
        };
        let tags: Vec<CV> = out.iter().map(|x| x.apply(&CV::Int(2)).unwrap()).collect();
        assert_eq!(tags, vec![s("b"), s("c"), s("a")]);
    }

    #[test]
    fn replay_checks_subset_count_and_expected_size_even_for_the_same_domain() {
        let domain = CV::set(&Default::default(), vec![CV::Int(1), CV::Int(2)]);
        let result = CV::set(
            &Default::default(),
            vec![CV::set(&Default::default(), vec![CV::Int(2)])],
        );
        let key = |n| Input::new(&warpspec_value::Value::Int(n), Budget::OUTSIDE_EVAL).unwrap();
        let call = DrawCall::RandomSetOfSubsets(
            key(1),
            key(1),
            Input::new(
                &warpspec_value::Value::Lazy(warpspec_value::Lazy::Interval(1, 2).into()),
                Budget::OUTSIDE_EVAL,
            )
            .unwrap(),
        );
        for (count, size) in [(1, 1), (2, 1), (1, 2)] {
            let mut b = Builtins::new(Config::default(), TlcOrder::default());
            b.enter(FrameKind::Assume, "ASSUME");
            b.enumerable = DrawStream::Replay(
                [StartupDraw {
                    call: call.clone(),
                    result: result.clone(),
                }]
                .into(),
            );
            let trial = b
                .java(
                    "Randomization!RandomSetOfSubsets",
                    &[CV::Int(count), CV::Int(size), domain.clone()],
                    &[],
                    &[],
                )
                .unwrap();
            if (count, size) == (1, 1) {
                assert_eq!(trial.unwrap(), result);
            } else {
                assert!(trial.is_err());
                assert!(matches!(b.enumerable, DrawStream::Mismatch(_)));
            }
        }
    }

    #[test]
    fn random_element_is_seeded_and_needs_a_frame() {
        let draw = |seed| {
            let mut b = Builtins::new(
                Config {
                    seed,
                    ..Config::default()
                },
                TlcOrder::default(),
            );
            b.enter(FrameKind::Assume, "ASSUME");
            let set = crate::cv::OrderTracker::default().describe(Sym::Subset(CV::set(
                &Default::default(),
                (1..=40).map(CV::Int).collect(),
            )));
            let v = b
                .tlc("RandomElement", std::slice::from_ref(&set), &[])
                .unwrap()
                .unwrap();
            assert!(v.member(&set, &crate::stage::TlcOrder::default()).unwrap());
            b.leave(true, "ASSUME").unwrap();
            v
        };
        assert_eq!(draw(Seed::Picked(7)), draw(Seed::Picked(7)));
        assert_ne!(draw(Seed::Picked(7)), draw(Seed::Picked(8)));

        // java.util.Random(7).nextDouble() selects the second member
        let mut b = Builtins::new(
            Config {
                seed: Seed::Given(7),
                ..Config::default()
            },
            TlcOrder::default(),
        );
        b.enter(FrameKind::Assume, "ASSUME");
        let value = b
            .tlc(
                "RandomElement",
                &[CV::set(&Default::default(), vec![CV::Int(1), CV::Int(2)])],
                &[],
            )
            .unwrap()
            .unwrap();
        assert_eq!(value, CV::Int(2));

        let mut b = Builtins::default();
        let err = b
            .tlc(
                "RandomElement",
                &[CV::set(&Default::default(), vec![CV::Int(1)])],
                &[],
            )
            .unwrap()
            .unwrap_err();
        assert!(err.message().contains("for each state"), "{err}");
        // a draw in a frame whose value turns out to depend on the state is refused
        b.enter(FrameKind::Def, "D");
        b.tlc(
            "RandomElement",
            &[CV::set(&Default::default(), vec![CV::Int(1)])],
            &[],
        )
        .unwrap()
        .unwrap();
        let err = b.leave(false, "Pick").err().unwrap();
        assert!(
            err.message().contains("each time TLC evaluates Pick"),
            "{err}"
        );
        assert_eq!(
            refused_call(&format!("invariant Inv: {err}")).as_deref(),
            Some("RandomElement")
        );
    }

    #[test]
    fn prints_and_registers_settle_with_their_frame() {
        let mut b = Builtins::default();
        b.enter(FrameKind::Assume, "ASSUME");
        b.print_t(&s("hi"));
        assert_eq!(
            b.tlc("TLCSet", &[CV::Int(1), CV::Int(5)], &[]).unwrap(),
            Ok(CV::Bool(true))
        );
        assert_eq!(b.tlc("TLCGet", &[CV::Int(1)], &[]).unwrap(), Ok(CV::Int(5)));
        assert_eq!(b.tlc("TLCGet", &[s("level")], &[]).unwrap(), Ok(CV::Int(0)));
        b.leave(true, "ASSUME 1").unwrap();
        assert_eq!(b.take_io().printed, vec!["\"hi\"".to_string()]);

        // a frame that depends on the state drops its print, noting it
        b.enter(FrameKind::Def, "D");
        b.print2(&s("x"), &CV::Int(1));
        b.leave(false, "Inv").unwrap();
        assert!(b.take_io().printed.is_empty());
        assert!(b.take_notes()[0].contains("Print in Inv not shown"));

        // TLCGet("level") outside an ASSUME is refused, and inside a definition evaluated
        // from an ASSUME it keeps the definition from being memoized
        let err = b.tlc("TLCGet", &[s("level")], &[]).unwrap().unwrap_err();
        assert_eq!(
            refused_call(&format!("CONSTRAINT 1: {err}")).as_deref(),
            Some("TLCGet(\"level\")")
        );
        b.enter(FrameKind::Assume, "ASSUME");
        b.enter(FrameKind::Def, "D");
        b.tlc("TLCGet", &[s("level")], &[]).unwrap().unwrap();
        assert_eq!(b.leave(true, "Lvl").unwrap(), super::Leave::Uncached);
        b.leave(true, "ASSUME 2").unwrap();
    }

    #[test]
    fn json_round_trips_as_the_json_module_does() {
        let v = CV::rec(vec![
            ("n".into(), CV::Int(3)),
            (
                "s".into(),
                CV::set(&Default::default(), vec![CV::Int(2), CV::Int(1)]),
            ),
            ("t".into(), CV::Tup(vec![s("a\nb"), CV::Bool(false)])),
            ("f".into(), CV::fun(vec![(CV::Int(2), CV::Int(0))])),
        ]);
        let j = json_node(&v, None, HeldFields::NORMALIZED).unwrap().0;
        assert_eq!(j, r#"{"f":{"2":0},"n":3,"s":[1,2],"t":["a\nb",false]}"#);
        // JSON reads the numeric function key back as a record field
        let mut data: serde_json::Value = serde_json::from_str(&j).unwrap();
        assert!(matches!(
            from_json(&Default::default(), &data, RecordMode::Compile),
            Err(crate::cv::Fault::Unsupported(_))
        ));
        data["f"] = serde_json::json!({"key":0});
        let back = from_json(&Default::default(), &data, RecordMode::Compile).unwrap();
        assert_eq!(back.field("n").unwrap(), CV::Int(3));
        assert_eq!(
            back.field("s").unwrap(),
            CV::Tup(vec![CV::Int(1), CV::Int(2)])
        );
        assert_eq!(
            back.field("f").unwrap(),
            CV::rec(vec![("key".into(), CV::Int(0))])
        );
    }

    #[test]
    fn java_format_takes_positional_and_sequential_strings() {
        let ps = vec!["{1, 2}".to_string(), "10".to_string()];
        assert_eq!(java_format("%1$s#%2$s", &ps).unwrap(), "{1, 2}#10");
        assert_eq!(java_format("%s,%s 100%%", &ps).unwrap(), "{1, 2},10 100%");
        assert!(java_format("%d", &ps).is_err());
    }

    #[test]
    fn permutations_past_eight_elements_stay_described() {
        let nine = CV::set((1..=9).map(CV::Int).collect());
        let order = TlcOrder::default();
        let p = permutations(&nine, &order).unwrap();
        assert!(matches!(&p, CV::Sym(s) if matches!(**s, Sym::Perms(_))));
        let id = CV::Tup((1..=9).map(CV::Int).collect());
        let mut swapped: Vec<CV> = (1..=9).map(CV::Int).collect();
        swapped.swap(0, 8);
        assert!(id.member(&p, &crate::stage::TlcOrder::default()).unwrap());
        assert!(
            CV::Tup(swapped)
                .member(&p, &crate::stage::TlcOrder::default())
                .unwrap()
        );
        let mut dup: Vec<CV> = (1..=9).map(CV::Int).collect();
        dup[0] = CV::Int(2);
        assert!(
            !CV::Tup(dup)
                .member(&p, &crate::stage::TlcOrder::default())
                .unwrap()
        );
        assert_eq!(
            permutations(&CV::set(vec![CV::Int(1), CV::Int(2)]), &order)
                .unwrap()
                .elems()
                .unwrap()
                .len(),
            2
        );
    }

    /// TLCEval and ToString refuse a set past -maxSetSize, which TLC fails to list where it
    /// holds it described, and walk an interval, which TLC lists with no `ValueVec`
    #[test]
    fn tlc_eval_and_to_string_refuse_sets_past_the_configured_bound() {
        let mut b = Builtins::new(
            Config {
                max_set_size: 11,
                ..Config::default()
            },
            TlcOrder::default(),
        );
        let ints = |n: i64| CV::set(&Default::default(), (1..=n).map(CV::Int).collect());
        let product =
            crate::cv::OrderTracker::default().describe(Sym::Product(vec![ints(4), ints(4)]));
        let interval = crate::cv::OrderTracker::default().describe(Sym::Interval(1, 12));
        for v in [ints(11), interval.clone(), CV::Tup(vec![ints(12)])] {
            assert_eq!(
                b.tlc("TLCEval", std::slice::from_ref(&v), &[]),
                Some(Ok(v.clone()))
            );
        }
        for v in [ints(12), product.clone()] {
            let Some(Err(e)) = b.tlc("TLCEval", std::slice::from_ref(&v), &[]) else {
                panic!("TLCEval({v}) is refused");
            };
            assert!(!e.is_tlc_error(), "{e}");
            assert!(e.message().contains("past -maxSetSize 11"), "{e}");
        }
        // ToString writes the sets inside a value too
        assert_eq!(
            b.tlc("ToString", &[interval], &[]),
            Some(Ok(CV::Str("1..12".into())))
        );
        let Some(Err(e)) = b.tlc("ToString", &[CV::Tup(vec![ints(12)])], &[]) else {
            panic!("ToString(<<1..12 listed>>) is refused");
        };
        assert!(!e.is_tlc_error(), "{e}");
        // the default bound lists them
        let mut b = Builtins::new(Config::default(), TlcOrder::default());
        assert_eq!(b.tlc("TLCEval", &[ints(12)], &[]), Some(Ok(ints(12))));
    }

    /// An interval past -maxSetSize is walked by `\subseteq` as TLC walks it, and listing it
    /// is a refusal, never TLC's evaluation error
    #[test]
    fn an_interval_past_the_bound_is_walked_and_never_a_false_error() {
        let iv = |lo, hi| crate::cv::OrderTracker::default().describe(Sym::Interval(lo, hi));
        let nat = crate::cv::OrderTracker::default().describe(Sym::Nat);
        let strings = crate::cv::OrderTracker::default().describe(Sym::Str);
        assert_eq!(iv(1, 1_000_001).subseteq(&nat), Ok(true));
        assert_eq!(iv(-1, 12).subseteq(&nat), Ok(false));
        assert_eq!(iv(1, 12).subseteq(&iv(0, 12)), Ok(true));
        assert_eq!(iv(1, 12).subseteq(&iv(2, 12)), Ok(false));
        let cup = CV::cup(&Default::default(), nat.clone(), strings.clone()).unwrap();
        assert_eq!(iv(0, 2_147_483_647).subseteq(&cup), Ok(true));
        // walked member by member where the first operand does not hold them all
        let listed = CV::set(&Default::default(), (0..=20).map(CV::Int).collect());
        assert_eq!(iv(1, 12).subseteq(&listed), Ok(true));
        assert_eq!(iv(1, 22).subseteq(&listed), Ok(false));
        // STRING first raises TLC's error testing an integer against it
        let first_str = crate::cv::OrderTracker::default().describe(Sym::Cup(vec![strings, nat]));
        assert!(
            iv(0, 12)
                .subseteq(&first_str)
                .is_err_and(|e| e.is_tlc_error())
        );
        let listing = iv(1, 12).elems().unwrap_err();
        assert!(!listing.is_tlc_error(), "{listing}");
    }

    #[test]
    fn jvm_properties_enforce_typed_property_policy() {
        // JVM-owned properties are always refused even when explicitly passed via -D
        let with_jvm = JvmProperties::parse(
            JvmProfile::Java,
            [
                "java.version=warpspec-sentinel",
                "java.vendor=sentinel",
                "sun.java.command=sentinel",
                "os.name=sentinel",
                "jdk.debug=sentinel",
                "native.encoding=sentinel",
                "stdin.encoding=sentinel",
                "foo=bar",
                "tlc2.tool.impl.Tool.cdot=TrUe",
                "tlc2.TLC.foo=custom",
            ],
        )
        .unwrap();
        for key in [
            "-Djava.version",
            "-Djava.vendor",
            "-Dsun.java.command",
            "-Dos.name",
            "-Djdk.debug",
            "-Dnative.encoding",
            "-Dstdin.encoding",
        ] {
            let err = with_jvm.get_tlc(key).unwrap_err();
            assert!(
                matches!(err, JvmPropertyError::Unsupported(ref m) if m.contains("JVM owns")),
                "{key}: {err:?}"
            );
        }
        // user properties and cdot follow TLC's rules
        assert_eq!(with_jvm.get_tlc("-Dfoo").unwrap(), "bar");
        assert_eq!(with_jvm.get_tlc("-Dunset.prop").unwrap(), "-Dunset.prop");
        assert_eq!(
            with_jvm.get_tlc("-Dtlc2.tool.impl.Tool.cdot").unwrap(),
            "TrUe"
        );
        assert!(with_jvm.cdot_disabled().is_none());
        assert_eq!(with_jvm.get_tlc("-Dtlc2.TLC.foo").unwrap(), "custom");
        // unset TLC-owned property is refused; empty key raises TLC's eval error
        let unset_tlc = with_jvm.get_tlc("-Dtlc2.TLC.bar").unwrap_err();
        assert!(
            matches!(unset_tlc, JvmPropertyError::Unsupported(ref m) if m.contains("TLC may set")),
            "{unset_tlc:?}"
        );
        let empty = with_jvm.get_tlc("-D").unwrap_err();
        assert_eq!(empty, JvmPropertyError::EmptyKey);
        // native profile defaults cdot to "true" while still refusing JVM-owned keys
        let native = JvmProperties::default();
        assert_eq!(
            native.get_tlc("-Dtlc2.tool.impl.Tool.cdot").unwrap(),
            "true"
        );
        assert!(native.cdot_disabled().is_none());
        assert!(native.get_tlc("-Djava.version").is_err());
    }

    #[test]
    fn random_element_large_interval_and_tlc_ints() {
        let draw_with = |cfg: Config, lo: i64, hi: i64| {
            let mut b = Builtins::new(cfg, TlcOrder::default());
            b.enter(FrameKind::Assume, "ASSUME");
            let iv = crate::cv::OrderTracker::default().describe(Sym::Interval(lo, hi));
            let r = b.tlc("RandomElement", &[iv], &[]).unwrap();
            let _ = b.leave(r.is_ok(), "ASSUME");
            r
        };

        // full 64-bit interval (span = 2^64) draws cleanly without div-by-zero
        let v1 = draw_with(
            Config {
                seed: Seed::Picked(1),
                ..Config::default()
            },
            i64::MIN,
            i64::MAX,
        )
        .unwrap();
        let v2 = draw_with(
            Config {
                seed: Seed::Picked(2),
                ..Config::default()
            },
            i64::MIN,
            i64::MAX,
        )
        .unwrap();
        assert!(matches!(v1, CV::Int(_)));
        assert!(matches!(v2, CV::Int(_)));
        assert_ne!(v1, v2);

        // wide signed interval spanning > i64::MAX stays within [lo, hi]
        let lo = -5_000_000_000_000_000_000i64;
        let hi = 5_000_000_000_000_000_000i64;
        for seed in 0..16u64 {
            let CV::Int(v) = draw_with(
                Config {
                    seed: Seed::Picked(seed),
                    ..Config::default()
                },
                lo,
                hi,
            )
            .unwrap() else {
                panic!("expected integer");
            };
            assert!(
                (lo..=hi).contains(&v),
                "seed {seed} drew {v} outside {lo}..{hi}"
            );
        }

        // under --tlc-ints, 0..2147483647 exceeds TLC's 32-bit IntervalValue.size()
        let err = draw_with(
            Config {
                tlc_ints: true,
                ..Config::default()
            },
            0,
            i32::MAX as i64,
        )
        .unwrap_err();
        assert!(err.is_tlc_error(), "{err}");
        assert!(
            err.message().contains("Size of interval value exceeds the maximum representable size (32bits): 0..2147483647."),
            "{err}"
        );

        // 1..2147483647 has size i32::MAX and succeeds under --tlc-ints
        let CV::Int(v) = draw_with(
            Config {
                tlc_ints: true,
                ..Config::default()
            },
            1,
            i32::MAX as i64,
        )
        .unwrap() else {
            panic!("expected integer");
        };
        assert!((1..=i32::MAX as i64).contains(&v), "{v}");
    }

    #[test]
    fn unseeded_random_element_records_read_effect_and_prints_bump_uncached() {
        let mut b = Builtins::new(Config::default(), TlcOrder::default());
        b.enter(FrameKind::Assume, "ASSUME");
        let u0 = b.uncached();
        b.print_t(&s("hi"));
        let u1 = b.uncached();
        assert!(u1 > u0, "print_t must advance uncached");
        b.print2(&s("a"), &CV::Int(1));
        let u2 = b.uncached();
        assert!(u2 > u1, "print2 must advance uncached");
        let _ = b
            .tlc(
                "RandomElement",
                &[CV::set(&Default::default(), vec![CV::Int(1), CV::Int(2)])],
                &[],
            )
            .unwrap()
            .unwrap();
        b.leave(true, "ASSUME").unwrap();
        let io = b.take_io();
        assert!(
            io.effects
                .iter()
                .any(|e| matches!(e, Effect::Reads(m) if m.contains("RandomElement"))),
            "unseeded RandomElement must record a read effect: {:?}",
            io.effects
        );

        // a picked seed stays cacheable under its seed flag (no extra random read effect)
        let mut b_seeded = Builtins::new(
            Config {
                seed: Seed::Picked(42),
                ..Config::default()
            },
            TlcOrder::default(),
        );
        b_seeded.enter(FrameKind::Assume, "ASSUME");
        let _ = b_seeded
            .tlc(
                "RandomElement",
                &[CV::set(&Default::default(), vec![CV::Int(1), CV::Int(2)])],
                &[],
            )
            .unwrap()
            .unwrap();
        b_seeded.leave(true, "ASSUME").unwrap();
        assert!(b_seeded.take_io().effects.is_empty());
    }

    #[test]
    fn pure_builtins_forbids_all_effectful_operations() {
        let mut b = Builtins::new(Config::default(), TlcOrder::default());
        b.enter(FrameKind::Assume, "ASSUME");
        let pure = PureBuiltins::new(&b);
        const { assert!(PureBuiltins::IS_PURE) };
        const { assert!(!EffectBuiltins::IS_PURE) };
        assert!(pure.with_effects(|_| ()).is_none());

        // Pure read-only queries work through PureBuiltins (&Builtins).
        assert_eq!(
            pure.read_builtins(|b| b.tlc_pure("ToString", &[CV::Int(42)], &[])),
            Some(Err(crate::cv::Fault::EffectRequired))
        );
        assert_eq!(
            pure.read_builtins(|b| b.tlc_pure("TLCEval", &[CV::Int(7)], &[])),
            Some(Ok(CV::Int(7)))
        );
        assert_eq!(
            pure.read_builtins(|b| b.tlc_name_pure("Any")),
            Some(Ok(crate::cv::OrderTracker::default().describe(Sym::Any)))
        );

        // a refused probe must leave the builtins unchanged
        assert_eq!(
            pure.read_builtins(|b| b.tlc_pure("TLCSet", &[CV::Int(1), CV::Int(2)], &[])),
            Some(Err(crate::cv::Fault::EffectRequired))
        );
        assert_eq!(
            pure.read_builtins(|b| b.tlc_pure(
                "RandomElement",
                &[CV::set(&Default::default(), vec![CV::Int(1), CV::Int(2)])],
                &[]
            )),
            Some(Err(crate::cv::Fault::EffectRequired))
        );
        assert_eq!(
            pure.read_builtins(|b| b.tlc_name_pure("JavaTime")),
            Some(Err(crate::cv::Fault::EffectRequired))
        );
        assert_eq!(
            pure.read_builtins(|b| b.java_pure(
                "IOUtils!IOExec",
                &[CV::Tup(vec![CV::Str("echo".into())])],
                &[HeldClass::Plain],
                &[]
            )),
            Some(Err(crate::cv::Fault::EffectRequired))
        );
        assert_eq!(
            pure.read_builtins(|b| b.java_pure(
                "CSV!CSVWrite",
                &[
                    CV::Str("%s".into()),
                    CV::Tup(vec![CV::Int(1)]),
                    CV::Str("out.csv".into())
                ],
                &[HeldClass::Plain; 3],
                &[]
            )),
            Some(Err(crate::cv::Fault::EffectRequired))
        );
        assert_eq!(pure.read_builtins(|b| b.uncached()), 0);
        b.leave(true, "ASSUME").unwrap();
        let io = b.take_io();
        assert!(io.printed.is_empty());
        assert!(io.writes.is_empty());
        assert!(io.effects.is_empty());
    }

    /// TLCFP of each value as TLC 2026.11.28 gives it under `-fp 3`, with "zeta" interned
    /// before "alpha": equal values in any form agree, and what TLC cannot order fails as in
    /// TLC, while what the generator cannot reproduce is refused
    #[test]
    fn tlcfp_is_tlcs() {
        let config = Config {
            fingerprint: Some(crate::fp64::POLYS[3]),
            ..Config::default()
        };
        let mut b = Builtins::new(config, TlcOrder::new(["zeta", "alpha"].map(String::from)));
        let mut fp = |v: CV| {
            b.java("TLCExt!TLCFP", &[v], &[HeldClass::Plain], &[])
                .expect("computed")
        };
        let st = |x: &str| CV::Str(x.into());
        let sym = |s: Sym| crate::cv::OrderTracker::default().describe(s);
        let record = |fs| crate::cv::Record::in_order(fs, RecordMode::Compile).unwrap();
        let names = || CV::set(&Default::default(), vec![st("zeta"), st("alpha")]);
        let empty_fcn = Ok(CV::Int(-1747993664));
        for (v, want) in [
            (names(), -1513802782),
            (
                record(vec![
                    ("zeta".into(), CV::Int(1)),
                    ("alpha".into(), CV::Int(2)),
                ]),
                237457325,
            ),
            (
                record(vec![
                    ("alpha".into(), CV::Int(2)),
                    ("zeta".into(), CV::Int(1)),
                ]),
                237457325,
            ),
            (
                CV::Fun(vec![(st("alpha"), CV::Int(0)), (st("zeta"), CV::Int(0))]),
                -240215558,
            ),
            (
                CV::set(&Default::default(), (1..=3).map(CV::Int).collect()),
                -606207455,
            ),
            (
                CV::set(
                    &Default::default(),
                    vec![
                        CV::Tup(vec![CV::Int(1), st("zeta")]),
                        CV::Tup(vec![CV::Int(1), st("alpha")]),
                    ],
                ),
                2083187189,
            ),
            (
                sym(Sym::FuncSet(
                    names(),
                    CV::set(&Default::default(), vec![CV::Bool(true)]),
                )),
                -1499971630,
            ),
            (sym(Sym::Subset(names())), -660455260),
            (CV::Int(-5), -389910166),
            (
                CV::set(
                    &Default::default(),
                    vec![
                        CV::set(&Default::default(), vec![CV::Int(2)]),
                        CV::set(&Default::default(), vec![CV::Int(1), CV::Int(3)]),
                        CV::set(&Default::default(), vec![]),
                    ],
                ),
                -1281910619,
            ),
        ] {
            assert_eq!(fp(v.clone()), Ok(CV::Int(want)), "TLCFP({v})");
        }
        assert_eq!(fp(CV::Tup(vec![])), empty_fcn);
        assert_eq!(fp(CV::Fun(vec![])), empty_fcn);
        assert_eq!(fp(record(vec![])), empty_fcn);
        // a function over 1..2 is the tuple it equals
        assert_eq!(
            fp(CV::Fun(vec![
                (CV::Int(1), CV::Int(10)),
                (CV::Int(2), CV::Int(20))
            ])),
            fp(CV::Tup(vec![CV::Int(10), CV::Int(20)]))
        );
        let err = fp(CV::set(&Default::default(), vec![CV::Int(1), st("zeta")])).unwrap_err();
        assert!(err.is_tlc_error(), "{err}");
        for v in [
            CV::set(&Default::default(), vec![CV::Model("m".into())]),
            sym(Sym::Nat),
            sym(Sym::Seq(CV::set(&Default::default(), vec![CV::Int(1)]))),
            CV::Int(i64::from(i32::MAX) + 1),
            // TLC orders strings by when it interned each, which is not known for this one
            CV::set(&Default::default(), vec![st("zeta"), st("unranked")]),
        ] {
            let err = fp(v.clone()).unwrap_err();
            assert!(!err.is_tlc_error(), "TLCFP({v}): {err}");
            assert!(
                crate::bundled::is_override_error(err.message()),
                "TLCFP({v}): {err}"
            );
        }
    }
}

#[derive(Debug)]
struct ReservedWrite {
    ticket: PendingWrite,
    write: Write,
}

impl AsRef<PendingWrite> for ReservedWrite {
    fn as_ref(&self) -> &PendingWrite {
        &self.ticket
    }
}

/// Ordered search, trace and postcondition writes for one verdict
#[derive(Debug, Default)]
pub struct FinalizerWrites(Vec<ReservedWrite>);

impl FinalizerWrites {
    /// Files that publication will change, in evaluation order
    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.0.iter().map(|w| w.write.path.as_path())
    }

    /// Transfer an ordered interpreter write with its search reservation
    pub fn stage_search(
        &mut self,
        ticket: PendingWrite,
        path: PathBuf,
        data: Vec<u8>,
        append: bool,
    ) {
        self.push(
            ticket,
            Write {
                path,
                data,
                append,
                mkdir: !append,
            },
        );
    }

    pub(crate) fn push(&mut self, ticket: PendingWrite, write: Write) {
        self.0.push(ReservedWrite { ticket, write });
    }

    pub(crate) fn overlay(&self, io: &mut Io) {
        io.writes.extend(self.0.iter().map(|w| w.write.clone()));
    }

    /// Verify all tickets before reading snapshots, creating directories or writing bytes
    pub fn publish(
        self,
        gate: &mut EffectGate,
        files: &mut StartupFiles,
    ) -> Result<PublishOutput, String> {
        gate.verify_writes(&self.0)
            .map_err(|e| e.to_string())?
            .commit(|permit, entry| {
                files.before_write(&entry.write.path);
                entry.write.apply(permit).map_err(|e| e.to_string())
            })
    }
}
