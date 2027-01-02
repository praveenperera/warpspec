//! How a run was started, which a spec reads as `TLCGet("config")` and `TLCGet("-D<name>")`
//!
//! [`RunSettings::field`] owns what each field holds, for the interpreter and the compiler alike

use warpspec_abi::finalization::narrow_stat_u64;

use crate::hir::{BuiltinId, Expr, ExprKind, Literal};
use crate::plan::ResolvedProgram;
use crate::startup::CompilerView;
use crate::{JvmProperties, JvmPropertyError};

/// The settings TLC keeps in `TLCGet("config")`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunSettings {
    pub mode: RunMode,
    /// Whether the check reports deadlocks
    pub deadlock: bool,
    /// TLC's `-workers`
    pub workers: u32,
    /// TLC's `-seed`, none where the run picks it
    pub seed: Option<u64>,
}

/// The kind of run, with the settings only that kind has
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunMode {
    /// A search of every state, by breadth or by depth
    Search {
        /// TLC's `-fp`, none where the run picks the polynomial
        fp: Option<u8>,
    },
    /// Random behaviors
    Walk {
        kind: WalkMode,
        /// None where the run has not read them yet
        bounds: Option<WalkBounds>,
    },
}

/// How a behavior chooses its next state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkMode {
    /// TLC's `-simulate`
    Simulate,
    /// TLC's `-generate`
    Generate,
}

/// How many behaviors a run takes, and how long they are
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WalkBounds {
    pub traces: i64,
    pub depth: u64,
}

/// What a setting holds
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Setting {
    Str(String),
    Int(i64),
    Bool(bool),
}

/// Why a setting holds no value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SettingError {
    /// TLC's own error, as for a field its record does not have
    Evaluation(String),
    /// TLC has a value that this run does not know
    Unknown(String),
}

/// An expression that reads a setting
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SettingRead<'p> {
    /// `TLCGet("config").field`
    Config(&'p str),
    /// `TLCGet("-D<name>")`
    Property(&'p str),
}

impl RunSettings {
    /// What `TLCGet("config").name` is
    pub fn field(&self, name: &str) -> Result<Setting, SettingError> {
        let text = |s: &str| Ok(Setting::Str(s.into()));
        // TLC reports its seed and polynomial as the Java longs they are
        let long = |v: i64| Setting::Str(v.to_string());
        let random = |what: &str, option: &str| {
            SettingError::Unknown(format!(
                "TLCGet(\"config\").{name}: TLC picks its {what} at random unless the command line gives one, so the value it reports is not known; give warpspec tlc {option}"
            ))
        };
        let unreported = || {
            Err(SettingError::Unknown(format!(
                "TLCGet(\"config\").{name}, a field of the run's settings warpspec does not report"
            )))
        };
        match (name, self.mode) {
            ("deadlock", _) => Ok(Setting::Bool(self.deadlock)),
            ("worker", _) => Ok(Setting::Int(self.workers.into())),
            ("seed", _) => (self.seed)
                .map(|s| long(s as i64))
                .ok_or_else(|| random("seed", "-seed N")),
            ("install", _) => Err(SettingError::Unknown(
                "TLCGet(\"config\").install: TLC reports the directory its own installation runs from, which warpspec does not know".into(),
            )),
            ("mode", RunMode::Search { .. }) => text("bfs"),
            ("fingerprint", RunMode::Search { fp }) => fp
                .and_then(|f| warpspec_modules::fp64::POLYS.get(usize::from(f)))
                .map(|&p| long(p))
                .ok_or_else(|| random("fingerprint polynomial", "-fp N")),
            ("mode", RunMode::Walk { kind, .. }) => text(match kind {
                WalkMode::Simulate => "simulate",
                WalkMode::Generate => "generate",
            }),
            ("sched", RunMode::Walk { .. }) => text("random"),
            // Simulator.<init> initializes aril = 0L before createConfig(), formatted as a
            // StringValue
            ("aril", RunMode::Walk { .. }) => Ok(long(0)),
            ("depth" | "traces", RunMode::Walk { bounds: None, .. }) => unreported(),
            (
                "depth",
                RunMode::Walk {
                    bounds: Some(WalkBounds { depth, .. }),
                    ..
                },
            ) => {
                // TLC's Simulator reports Integer.MAX_VALUE (unbounded depth) as -1
                Ok(Setting::Int(if depth >= i32::MAX as u64 {
                    -1
                } else {
                    narrow_stat_u64(depth)
                }))
            }
            (
                "traces",
                RunMode::Walk {
                    bounds: Some(WalkBounds { traces, .. }),
                    ..
                },
            ) => Ok(Setting::Int(i64::from(traces as i32))),
            (_, RunMode::Search { .. } | RunMode::Walk { .. }) => Err(SettingError::Evaluation(
                format!("Attempted to select nonexistent field \"{name}\" from TLCGet(\"config\")"),
            )),
        }
    }

    /// The fields of the record, the installation directory last
    pub fn fields(&self) -> &'static [&'static str] {
        match self.mode {
            RunMode::Walk { .. } => &[
                "mode", "depth", "traces", "deadlock", "worker", "seed", "sched", "aril", "install",
            ],
            RunMode::Search { .. } => &[
                "mode",
                "deadlock",
                "worker",
                "seed",
                "fingerprint",
                "install",
            ],
        }
    }

    /// These settings without those a spec that reads none of them cannot tell apart
    pub fn unread(&self) -> Self {
        Self {
            mode: RunMode::Search { fp: None },
            deadlock: self.deadlock,
            workers: 1,
            seed: None,
        }
    }
}

impl<'p> SettingRead<'p> {
    fn of(program: &'p ResolvedProgram, e: &Expr) -> Option<Self> {
        match &e.kind {
            ExprKind::Field(record, name) if literal_key(program, record) == Some("config") => {
                Some(Self::Config(program.names.text(*name)))
            }
            _ => literal_key(program, e)
                .filter(|key| key.starts_with("-D"))
                .map(Self::Property),
        }
    }

    fn value(self, run: &RunSettings, jvm: &JvmProperties) -> Result<Setting, SettingError> {
        match self {
            Self::Config(name) => run.field(name),
            Self::Property(key) => jvm
                .get_tlc(key)
                .map(Setting::Str)
                .map_err(SettingError::from),
        }
    }
}

impl From<JvmPropertyError> for SettingError {
    fn from(e: JvmPropertyError) -> Self {
        match e {
            JvmPropertyError::EmptyKey => Self::Evaluation("key can't be empty".into()),
            JvmPropertyError::Unsupported(why) => Self::Unknown(why),
        }
    }
}

/// The literal string key `e` passes to `TLCGet`
fn literal_key<'p>(program: &'p ResolvedProgram, e: &Expr) -> Option<&'p str> {
    let ExprKind::Builtin(BuiltinId::TlcGet, args) = &e.kind else {
        return None;
    };
    match args.as_slice() {
        [key] => match &key.kind {
            ExprKind::Lit(Literal::Str(name)) => Some(program.names.text(*name)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `e` reads a setting anywhere
fn reads(program: &ResolvedProgram, e: &Expr) -> bool {
    let mut found = SettingRead::of(program, e).is_some();
    e.each_child(&mut |child| found = found || reads(program, child));
    found
}

impl CompilerView<'_> {
    /// What `e` gives in every state, where it reads how the run was started
    pub fn setting(&self, e: &Expr) -> Option<Result<Setting, SettingError>> {
        SettingRead::of(self.program, e).map(|read| read.value(&self.config.run, self.jvm))
    }

    /// Whether the spec reads how the run was started, so that code compiled for one run may not
    /// fit another
    pub fn reads_settings(&self) -> bool {
        (self.program.ops.iter()).any(|(_, op)| reads(self.program, &op.body))
    }
}
