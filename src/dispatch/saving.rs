//! The checkpoints of a check the interpreter searches.
//!
//! [`Opening`] says what the search goes on from and where it saves. The interpreter goes on
//! from its own checkpoints alone. Where the compiler cannot go on from one it saved, for a
//! reason of the spec, the interpreter starts at Init and says so at once
use std::io::{Read, Write};
use std::path::{Path as FsPath, PathBuf};

use warpspec_abi::wire::CheckpointReport;
use warpspec_host::{CheckpointArgs, SavedBy, SearchBoundary, SearchCheckpoints, SearchTotals};
use warpspec_interp::{
    Boundary, Checkpoints, LiveEffects, Options, ReadyRun, SaveError, Stats, Stop, Unsaved,
};

use super::Path;
use crate::report::{self, Fallback, FallbackKind};
use crate::request::settings::Note;

/// The checkpoints a check's options ask for
#[derive(Clone)]
pub(crate) struct Saving {
    args: CheckpointArgs,
    /// What the check runs with, which the run that goes on from a checkpoint must share
    options: Options,
}

impl Saving {
    pub(super) fn of(args: &CheckpointArgs, options: &Options) -> Option<Self> {
        args.active().then(|| Self {
            args: args.clone(),
            options: options.clone(),
        })
    }
}

impl Saving {
    /// The directory a later run of this check can go on from, where the engine on `path` left a
    /// checkpoint in one
    pub(crate) fn kept(&self, path: Option<&Path>) -> Option<&FsPath> {
        let by = match path {
            Some(Path::Compiled(_)) => SavedBy::Compiled,
            Some(Path::Interpreter | Path::Fallback(_)) => SavedBy::Interpreter,
            Some(Path::Device(..) | Path::InitialStates(_)) | None => return None,
        };
        [&self.args.checkpoint, &self.args.recover]
            .into_iter()
            .flatten()
            .map(PathBuf::as_path)
            .find(|dir| SavedBy::read(dir) == Some(by))
    }
}

/// Where an interpreter's search saves itself
pub(super) struct Saves {
    session: SearchCheckpoints,
    /// Why it cannot be saved, once a save found out. No later one is tried
    unsaved: Option<Unsaved>,
    /// Whether the user reads notes as they come
    tells: bool,
}

/// The checkpoints of a search the interpreter is about to start, not opened yet
pub(super) struct Opening {
    begins: Begins,
    options: Options,
}

/// What a search the interpreter starts makes of the options
enum Begins {
    /// As the options say
    Asked(CheckpointArgs),
    /// At Init, saving over what a compiled search of this same check saved in the directory
    Again(CheckpointArgs),
}

impl Opening {
    /// The checkpoints of the search `ready` is about to make in the compiler's place for
    /// `fallback`, none where the options ask for none or there is no search. `output` still
    /// says which engine ran before it
    pub(super) fn of(
        ready: &ReadyRun<'_, LiveEffects>,
        fallback: Option<&Fallback>,
        output: &mut report::Output,
    ) -> Option<Self> {
        let Saving { args, options } = output.saving.clone()?;
        if ready.is_stateless() && args.recover.is_none() {
            return None;
        }
        let begins = Begins::of(args, fallback, output)?;
        Some(Self { begins, options })
    }

    /// Opens them, which takes SIGINT and SIGTERM until they close: the handlers the search has
    /// besides are installed before
    pub(super) fn open(
        self,
        ready: &ReadyRun<'_, LiveEffects>,
        output: &report::Output,
    ) -> Result<Option<Saves>, Stop> {
        let Self { begins, options } = self;
        let workers = ready.reads_settings().then(|| options.tlc_workers());
        let search = crate::cache::key::search_key(ready.source_deps(), &options, workers);
        let session = match begins {
            Begins::Asked(args) => SearchCheckpoints::open(&args, &search.to_string()),
            Begins::Again(args) => SearchCheckpoints::open_again(&args, &search.to_string()),
        };
        let session = session.map_err(|e| Stop::Fault(e.to_string()))?;
        Ok(session.map(|session| Saves {
            session,
            unsaved: None,
            tells: output.notes_on_stderr(),
        }))
    }
}

impl Saves {
    /// Ends the session once the search is over, and gives what it reports
    pub(super) fn close(self, output: &mut report::Output) -> CheckpointReport {
        if let Some(why) = self.unsaved {
            output.noted(Note::Unsaved(why));
        }
        self.session.summary()
    }
}

impl Begins {
    /// None where the search may save nothing
    fn of(
        asked: CheckpointArgs,
        fallback: Option<&Fallback>,
        output: &mut report::Output,
    ) -> Option<Self> {
        let Some(fallback) = fallback else {
            return Some(Self::Asked(asked));
        };
        // a compiled search opens its checkpoints before it takes a step, so one that ran was
        // the search they hold
        let ran = matches!(output.answered_path(), Some(Path::Compiled(_)))
            && !matches!(
                fallback.kind,
                FallbackKind::Routed(_) | FallbackKind::Declined(_)
            );
        let from = asked
            .recover
            .clone()
            .filter(|from| SavedBy::read(from) == Some(SavedBy::Compiled));
        let Some(from) = from else {
            return Some(match ran {
                true => Self::Again(asked),
                false => Self::Asked(asked),
            });
        };
        let other = asked.checkpoint.filter(|to| !same(to, &from));
        let to: Option<PathBuf> = match (ran, other) {
            (_, Some(other)) => Some(other),
            (true, None) => Some(from.clone()),
            (false, None) => None,
        };
        let replaces = to.as_deref().is_some_and(|to| same(to, &from));
        output.announce(Note::Restarted {
            from,
            why: fallback.why.clone(),
            replaces,
            saves: to.is_some(),
        });
        let args = CheckpointArgs {
            checkpoint: Some(to?),
            recover: None,
            ..asked
        };
        Some(match ran {
            true => Self::Again(args),
            false => Self::Asked(args),
        })
    }
}

/// Whether two paths name one directory
fn same(a: &FsPath, b: &FsPath) -> bool {
    match (a.canonicalize(), b.canonicalize()) {
        (Ok(a), Ok(b)) => a == b,
        (Ok(_) | Err(_), _) => a == b,
    }
}

impl Checkpoints for Saves {
    fn resume(&mut self) -> Result<Option<Box<dyn Read>>, String> {
        let saved = self.session.resume().map_err(|e| e.to_string())?;
        Ok(saved.map(|saved| Box::new(saved) as Box<dyn Read>))
    }

    fn boundary(
        &mut self,
        at: &Stats,
        save: &mut dyn FnMut(&mut dyn Write) -> Result<(), SaveError>,
    ) -> Result<Boundary, String> {
        if self.unsaved.is_some() {
            return Ok(Boundary::Continue);
        }
        let totals = SearchTotals {
            init: at.init.map_or(0, |init| init.generated),
            generated: at.generated,
            distinct: at.distinct,
            depth: at.depth,
            widest: at.widest_level,
        };
        let mut write = |out: &mut dyn Write| match save(out) {
            Ok(()) => Ok(Ok(())),
            Err(SaveError::Unsaved(why)) => Ok(Err(why)),
            Err(SaveError::Write(e)) => Err(e),
        };
        let done = self.session.boundary(totals, &mut write);
        Ok(match done.map_err(|e| e.to_string())? {
            SearchBoundary::Continue => Boundary::Continue,
            SearchBoundary::Pause => Boundary::Pause,
            SearchBoundary::Unsaved(why) => {
                if self.tells {
                    eprintln!("note: {}", Note::Unsaved(why.clone()));
                }
                self.unsaved = Some(why);
                Boundary::Continue
            }
        })
    }
}
