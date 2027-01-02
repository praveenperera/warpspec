//! Where a check ran, which every report names in its own words
use super::{Output, Started};
use crate::device::Backend;
use crate::dispatch::{CpuEngine, Path};
use std::{fmt, num::NonZeroU32};

/// The engine that took the check's path
pub(super) enum Ran<'a> {
    Device {
        backend: Backend,
        name: &'a str,
    },
    Cpu {
        engine: CpuEngine,
        threads: u32,
    },
    /// No search ran: the interpreter checked the initial states alone, for this reason
    InitialStates(&'a str),
}

impl<'a> Ran<'a> {
    /// Where `output`'s check ran, none before a path took it. `searched` is the number of
    /// workers a finished search counted, where a spec kept it from using all it was given
    pub(super) fn of(output: &'a Output, searched: Option<NonZeroU32>) -> Option<Self> {
        let Started { path, .. } = output.path.as_ref()?;
        let request = output.request.as_ref()?;
        let threads = match output.dfid {
            Some(_) => 1,
            None => searched.map_or(request.workers, NonZeroU32::get),
        };
        Some(match path {
            Path::Device(backend, name) => Self::Device {
                backend: *backend,
                name,
            },
            Path::Compiled(engine) => Self::Cpu {
                engine: CpuEngine::Compiled(*engine),
                threads,
            },
            Path::Interpreter | Path::Fallback(_) => Self::Cpu {
                engine: CpuEngine::Interpreter,
                threads,
            },
            Path::InitialStates(why) => Self::InitialStates(why),
        })
    }
}

/// As the text report's first line ends, after the files it names
impl fmt::Display for Ran<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device { name, .. } => write!(f, "on {name}"),
            Self::Cpu { engine, threads } => {
                let plural = if *threads == 1 { "" } else { "s" };
                write!(
                    f,
                    "on the CPU ({threads} thread{plural}) with the {}",
                    engine.name()
                )
            }
            Self::InitialStates(_) => f.write_str("on the CPU with the interpreter"),
        }
    }
}
