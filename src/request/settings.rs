//! The settings a check takes from the environment, each read once into its type. This is the
//! only file that reads their text
//!
//! A value of whitespace alone is unset. A value a setting cannot read never stops a check by
//! itself: the check runs as if it were unset and a [`Note`] names the setting and the value

use std::ffi::OsString;
use std::fmt;
use std::time::Duration;

use super::{CacheLimit, CudaBackend, parse_bytes, parse_limit};
use crate::dispatch::{room::StorageOption, tier0::RacePolicy};

/// A variable of the environment a check reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Setting {
    /// The cap on the managed cache
    CacheMax,
    /// The cap on compiled code in the cache
    CodeCacheMax,
    /// A ceiling in milliseconds on automatic compilation while tier 0's probe runs. Unset, `0`
    /// and the words for off leave compilation unbounded
    CompileMaxMs,
    /// What compiles CUDA kernels
    CudaBackend,
    /// Nothing any more: where a search runs was its choice in 0.4.0
    IsolateRunner,
    /// The memory a temporal check's compiled state graph may hold before it goes to files
    LiveSpillRam,
    /// How often progress is shown, in seconds
    ProgressInterval,
    /// Whether tier 0 probes a check
    Tier0,
    /// The probe's head start in milliseconds, and how long a bounded probe searches
    Tier0MaxMs,
    /// The most distinct states a bounded probe keeps
    Tier0MaxStates,
    /// Which engines race for a check. A value it cannot read stops the check
    Tier0Policy,
    /// Whether an automatic probe races the native build with no limit. Unset, it races unless
    /// [`Setting::Tier0MaxStates`] or [`Setting::Tier0MaxMs`] asks for a bounded cold check
    Tier0Race,
}

impl Setting {
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::CacheMax => "WARPSPEC_CACHE_MAX",
            Self::CodeCacheMax => "WARPSPEC_CODE_CACHE_MAX",
            Self::CompileMaxMs => "WARPSPEC_COMPILE_MAX_MS",
            Self::CudaBackend => "WARPSPEC_CUDA_BACKEND",
            Self::IsolateRunner => "WARPSPEC_ISOLATE_RUNNER",
            Self::LiveSpillRam => "WARPSPEC_LIVE_SPILL_RAM",
            Self::ProgressInterval => "WARPSPEC_PROGRESS_INTERVAL",
            Self::Tier0 => "WARPSPEC_TIER0",
            Self::Tier0MaxMs => "WARPSPEC_TIER0_MAX_MS",
            Self::Tier0MaxStates => "WARPSPEC_TIER0_MAX_STATES",
            Self::Tier0Policy => "WARPSPEC_TIER0_POLICY",
            Self::Tier0Race => "WARPSPEC_TIER0_RACE",
        }
    }

    /// The setting's value in `env` as `parse` reads its trimmed text, none where it is unset
    fn read<T>(
        self,
        env: &impl Fn(&str) -> Option<OsString>,
        parse: impl FnOnce(&str) -> Result<T, String>,
    ) -> Result<Option<T>, Invalid> {
        let Some(value) = env(self.name()) else {
            return Ok(None);
        };
        let invalid = |why| Invalid { setting: self, why };
        let Some(text) = value.to_str() else {
            return Err(invalid(format!("{value:?} is not UTF-8")));
        };
        match text.trim() {
            "" => Ok(None),
            text => parse(text).map(Some).map_err(invalid),
        }
    }
}

/// A value its setting cannot read, and why, which quotes the value
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Invalid {
    setting: Setting,
    why: String,
}

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.setting.name(), self.why)
    }
}

/// What names the budget a temporal check's state graph was given
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GraphBudget {
    /// `--spill`, with `--spill-ram` or without
    Spill,
    /// [`Setting::LiveSpillRam`]
    Environment,
}

/// [`Setting::LiveSpillRam`] as read before the spec shows whether the check needs it
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) enum LiveSpillRam {
    #[default]
    Unset,
    Bytes(u64),
    /// Stops a check of temporal properties, which would take the default for the user's limit
    Invalid(Invalid),
}

impl LiveSpillRam {
    pub(crate) fn read(env: &impl Fn(&str) -> Option<OsString>, notes: &mut Vec<Note>) -> Self {
        match Setting::LiveSpillRam.read(env, parse_bytes) {
            Ok(None) => Self::Unset,
            Ok(Some(bytes)) => Self::Bytes(bytes),
            Err(invalid) => {
                notes.push(Note::Unbudgeted(invalid.clone()));
                Self::Invalid(invalid)
            }
        }
    }
}

/// What a check tells its user about a setting beside its answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Note {
    /// The check runs as if the setting were unset
    Ignored(Invalid),
    /// The budget of a temporal check's state graph is no byte count. Only such a check needs
    /// it, and stops
    Unbudgeted(Invalid),
    /// The setting changes nothing in this version
    Retired(Setting),
    /// The interpreter searched, which keeps whole states in memory where a compiled search
    /// writes files past the budget of this option
    Unspilled(StorageOption),
    /// The interpreter searched without the budget of [`Setting::LiveSpillRam`], as its state
    /// graph stays in memory
    GraphInMemory,
    /// The spec has no variables, so no search saves a checkpoint
    NothingToSave,
    /// The compiled search could not go on from its checkpoint, so the interpreter starts again
    Restarted {
        from: std::path::PathBuf,
        why: String,
        /// Whether its first save replaces that checkpoint
        replaces: bool,
        /// Whether it saves at all
        saves: bool,
    },
    /// The interpreter's search could not be saved, for this reason
    Unsaved(warpspec_interp::Unsaved),
}

impl fmt::Display for Note {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ignored(invalid) => write!(f, "{invalid}; the default applies"),
            Self::Unbudgeted(invalid) => {
                write!(f, "{invalid}; only a check of temporal properties uses it")
            }
            Self::Retired(setting) => write!(
                f,
                "{} has no effect any more: every compiled search runs inside warpspec",
                setting.name()
            ),
            Self::Unspilled(option) => write!(
                f,
                "{} wrote no file: the interpreter searched, which keeps whole states in memory",
                option.flag()
            ),
            Self::NothingToSave => write!(
                f,
                "--checkpoint saved nothing: the spec has no variables, so there is no search"
            ),
            Self::Restarted {
                from,
                why,
                replaces,
                saves,
            } => {
                let from = from.display();
                write!(
                    f,
                    "the compiled search cannot go on from the checkpoint in {from}: {why}. The \
                     interpreter starts again from Init, so what the earlier run printed is \
                     printed again. "
                )?;
                match (replaces, saves) {
                    (true, _) => write!(f, "Its first save replaces that checkpoint"),
                    (false, true) => write!(f, "That checkpoint stays as it is"),
                    (false, false) => {
                        write!(f, "That checkpoint stays as it is, and this run saves none")
                    }
                }
            }
            Self::Unsaved(why) => write!(
                f,
                "--checkpoint saves this search no further, which goes on: {why}"
            ),
            Self::GraphInMemory => write!(
                f,
                "{} had no effect: the interpreter searched, which keeps the state graph in memory",
                Setting::LiveSpillRam.name()
            ),
        }
    }
}

/// `read`, or unset with a note where it is invalid
fn or_unset<T>(read: Result<Option<T>, Invalid>, notes: &mut Vec<Note>) -> Option<T> {
    read.unwrap_or_else(|invalid| {
        notes.push(Note::Ignored(invalid));
        None
    })
}

/// How tier 0 runs beside a check
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Tier0 {
    pub(crate) enabled: Option<bool>,
    pub(crate) race: Option<bool>,
    pub(crate) max_states: Option<u64>,
    pub(crate) max_ms: Option<u64>,
}

/// The settings that say how a check runs and shows itself, and change no answer
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Settings {
    pub(crate) tier0: Tier0,
    pub(crate) compile_ceiling: Option<Duration>,
    pub(crate) progress_interval: Option<Duration>,
    /// What the check says about the settings it read, in the order it read them
    pub(crate) notes: Vec<Note>,
}

impl Settings {
    pub(crate) fn read(env: &impl Fn(&str) -> Option<OsString>) -> Self {
        let mut notes = Vec::new();
        if let Ok(Some(())) | Err(_) = Setting::IsolateRunner.read(env, |_| Ok(())) {
            notes.push(Note::Retired(Setting::IsolateRunner));
        }
        let mut switch = |setting: Setting| or_unset(setting.read(env, parse_switch), &mut notes);
        let (enabled, race) = (switch(Setting::Tier0), switch(Setting::Tier0Race));
        let mut count = |setting: Setting| or_unset(setting.read(env, parse_count), &mut notes);
        let tier0 = Tier0 {
            enabled,
            race,
            max_states: count(Setting::Tier0MaxStates),
            max_ms: count(Setting::Tier0MaxMs),
        };
        let ceiling = Setting::CompileMaxMs.read(env, parse_ceiling);
        let interval = Setting::ProgressInterval.read(env, parse_interval);
        Self {
            tier0,
            compile_ceiling: or_unset(ceiling, &mut notes).flatten(),
            progress_interval: or_unset(interval, &mut notes),
            notes,
        }
    }
}

/// The cap `setting` puts on a cache, where it is a check's to use
pub(super) fn cache_limit(
    setting: Setting,
    env: &impl Fn(&str) -> Option<OsString>,
    notes: &mut Vec<Note>,
) -> Option<CacheLimit> {
    or_unset(read_cache_limit(setting, env), notes)
}

/// The cap `setting` puts on a cache, for a command about the cache itself
pub(crate) fn read_cache_limit(
    setting: Setting,
    env: &impl Fn(&str) -> Option<OsString>,
) -> Result<Option<CacheLimit>, Invalid> {
    setting.read(env, parse_limit)
}

/// Which engines race for a check, where the user says so
pub(crate) fn race_policy(
    env: &impl Fn(&str) -> Option<OsString>,
) -> Result<Option<RacePolicy>, Invalid> {
    Setting::Tier0Policy.read(env, RacePolicy::parse)
}

/// What compiles CUDA kernels, for a check that must run on the GPU
pub(super) fn read_cuda_backend(
    env: &impl Fn(&str) -> Option<OsString>,
) -> Result<Option<CudaBackend>, Invalid> {
    Setting::CudaBackend.read(env, |text| match text {
        "ptx" => Ok(CudaBackend::Ptx),
        "nvrtc" => Ok(CudaBackend::Nvrtc),
        _ => Err(format!("{text:?} is neither nvrtc nor ptx")),
    })
}

/// What compiles CUDA kernels, for a check the CPU may answer too
pub(super) fn cuda_backend(
    env: &impl Fn(&str) -> Option<OsString>,
    notes: &mut Vec<Note>,
) -> Option<CudaBackend> {
    or_unset(read_cuda_backend(env), notes)
}

fn parse_switch(text: &str) -> Result<bool, String> {
    match text.to_ascii_lowercase().as_str() {
        "on" | "1" | "true" | "yes" => Ok(true),
        "off" | "0" | "false" | "no" => Ok(false),
        _ => Err(format!("{text:?} is neither on nor off")),
    }
}

fn parse_count(text: &str) -> Result<u64, String> {
    text.parse()
        .map_err(|_| format!("{text:?} is no whole number of 0 or more"))
}

/// A ceiling in milliseconds, none where the text turns it off
fn parse_ceiling(text: &str) -> Result<Option<Duration>, String> {
    match text.to_ascii_lowercase().as_str() {
        "off" | "none" | "false" | "no" | "unlimited" => Ok(None),
        _ => match text.parse::<u64>() {
            Ok(0) => Ok(None),
            Ok(ms) => Ok(Some(Duration::from_millis(ms))),
            Err(_) => Err(format!("{text:?} is neither milliseconds nor off")),
        },
    }
}

fn parse_interval(text: &str) -> Result<Duration, String> {
    text.parse()
        .ok()
        .and_then(|seconds| Duration::try_from_secs_f64(seconds).ok())
        .filter(|interval| !interval.is_zero())
        .ok_or_else(|| format!("{text:?} is no number of seconds above 0"))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// The environment that holds `vars` alone
    pub(crate) fn env<'a>(vars: &'a [(Setting, &'a str)]) -> impl Fn(&str) -> Option<OsString> {
        move |key| {
            let set = vars.iter().find(|(setting, _)| setting.name() == key);
            set.map(|(_, value)| value.into())
        }
    }

    const READ_HERE: [Setting; 6] = [
        Setting::Tier0,
        Setting::Tier0Race,
        Setting::Tier0MaxStates,
        Setting::Tier0MaxMs,
        Setting::CompileMaxMs,
        Setting::ProgressInterval,
    ];

    #[test]
    fn an_invalid_setting_leaves_its_default_and_a_note() {
        for setting in READ_HERE {
            for value in ["bogus", "-1", "1.5x"] {
                let read = Settings::read(&env(&[(setting, value)]));
                let [note @ Note::Ignored(invalid)] = &read.notes[..] else {
                    panic!("{setting:?}={value}: {read:?}");
                };
                assert_eq!(invalid.setting, setting);
                let shown = note.to_string();
                assert!(shown.starts_with(setting.name()), "{shown}");
                assert!(shown.contains(&format!("{value:?}")), "{shown}");
                let notes = read.notes.clone();
                let unset = Settings {
                    notes,
                    ..Settings::default()
                };
                assert_eq!(read, unset, "{setting:?}={value}");
            }
            for blank in ["", " \t "] {
                assert_eq!(
                    Settings::read(&env(&[(setting, blank)])),
                    Settings::default()
                );
            }
        }
        for zero in ["0", "0.0", "-0", "inf", "nan", "1e300"] {
            let read = Settings::read(&env(&[(Setting::ProgressInterval, zero)]));
            assert_eq!(read.progress_interval, None, "{zero}");
            assert_eq!(read.notes.len(), 1, "{zero}");
        }
    }

    #[test]
    fn valid_settings_are_typed_without_a_note() {
        let read = Settings::read(&env(&[
            (Setting::Tier0, " ON "),
            (Setting::Tier0Race, "off"),
            (Setting::Tier0MaxStates, "0"),
            (Setting::Tier0MaxMs, " 900 "),
            (Setting::CompileMaxMs, "2500"),
            (Setting::ProgressInterval, "0.5"),
        ]));
        let want = Settings {
            tier0: Tier0 {
                enabled: Some(true),
                race: Some(false),
                max_states: Some(0),
                max_ms: Some(900),
            },
            compile_ceiling: Some(Duration::from_millis(2500)),
            progress_interval: Some(Duration::from_millis(500)),
            notes: Vec::new(),
        };
        assert_eq!(read, want);
        for off in ["off", "0", "FALSE", " no "] {
            let read = Settings::read(&env(&[(Setting::Tier0, off)]));
            assert_eq!(read.tier0.enabled, Some(false), "{off:?}");
        }
        for off in ["0", "off", "OFF", "none", "false", "no", "unlimited", " 0 "] {
            let read = Settings::read(&env(&[(Setting::CompileMaxMs, off)]));
            assert_eq!(read, Settings::default(), "{off:?}");
        }
    }

    #[test]
    fn a_retired_setting_is_named_whatever_its_value() {
        for value in ["1", "0", "anything"] {
            let read = Settings::read(&env(&[(Setting::IsolateRunner, value)]));
            assert_eq!(read.notes, [Note::Retired(Setting::IsolateRunner)]);
        }
        let blank = Settings::read(&env(&[(Setting::IsolateRunner, " ")]));
        assert_eq!(blank, Settings::default());
    }
}
