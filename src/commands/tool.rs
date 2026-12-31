//! What a `warpspec tlc` command asks of its output: the stream's form, the `-userFile`s and the
//! progress shown while a search runs
use crate::progress::{Cadence, Render, Search, Tick};
use crate::report::tlc::{Rate, Stream, Tlc};
use crate::report::transcript::{Explores, LiveTranscript, OrderedTranscript};
use std::{
    fs::File,
    io::{self, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, atomic::AtomicBool},
    time::{Duration, Instant},
};
use warpspec_host::progress::Snapshot;
use warpspec_interp::{AfterAssigned, CheckMessages, InitCount, PrintLog, print_text};

pub(super) fn bad_command(tool: bool, error: &super::ArgError) -> ExitCode {
    Stream::new(tool).bad_command(error)
}

/// The `-userFile`s a command names, in order: TLC creates each and prints to the last
pub(crate) struct UserFiles {
    pub(crate) earlier: Vec<PathBuf>,
    pub(crate) last: PathBuf,
}

/// Each log stays untouched until the check answers, prints, writes to it or starts a process
#[derive(Debug)]
pub(crate) struct OpenedFiles {
    earlier: Vec<OpenedFile>,
    last: OpenedFile,
}

#[derive(Debug)]
struct OpenedFile {
    path: PathBuf,
    file: UserFile,
    /// Whether opening it made the file
    made: bool,
    taken: OnceLock<()>,
}

impl OpenedFile {
    fn open(path: &Path) -> io::Result<Self> {
        let made = File::create_new(path);
        let (file, made) = match made {
            Ok(file) => (file, true),
            // a failure here is the open's own, which also reports why no file could be made
            Err(_) => {
                let mut options = File::options();
                (
                    options
                        .write(true)
                        .create(true)
                        .truncate(false)
                        .open(path)?,
                    false,
                )
            }
        };
        Ok(Self {
            path: path.into(),
            file: UserFile::new(file)?,
            made,
            taken: OnceLock::new(),
        })
    }

    /// Empty the log only before its first writer, not again when prints are published
    fn take(&self) -> io::Result<()> {
        if self.taken.get().is_none() {
            self.file.empty()?;
            self.taken.get_or_init(|| ());
        }
        Ok(())
    }

    #[cfg(unix)]
    fn matches(&self, path: &Path) -> bool {
        use std::os::unix::fs::MetadataExt;
        let UserFile::Regular(file) = &self.file else {
            return false;
        };
        matches!((file.metadata(), path.metadata()), (Ok(a), Ok(b)) if a.dev() == b.dev() && a.ino() == b.ino())
    }

    #[cfg(not(unix))]
    fn matches(&self, path: &Path) -> bool {
        matches!((self.path.canonicalize(), path.canonicalize()), (Ok(a), Ok(b)) if a == b)
    }
}

impl Drop for OpenedFile {
    fn drop(&mut self) {
        if self.made && self.taken.get().is_none() {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

impl OpenedFiles {
    fn open(files: &UserFiles) -> io::Result<Self> {
        let earlier = files.earlier.iter().map(|path| OpenedFile::open(path));
        Ok(Self {
            earlier: earlier.collect::<io::Result<_>>()?,
            last: OpenedFile::open(&files.last)?,
        })
    }

    /// Makes the files this run's, emptied as TLC leaves them before it prints
    fn take(&self) -> io::Result<&UserFile> {
        for opened in self.earlier.iter().chain([&self.last]) {
            opened.take()?;
        }
        Ok(&self.last.file)
    }
}

/// Where the spec's prints go
enum UserLog {
    /// No `-userFile`: standard output
    Console,
    /// `-userFile`s not opened yet, as a command that stops before it runs leaves them
    /// untouched
    Named(UserFiles),
    Open(Arc<OpenedFiles>),
}

/// Where a command's prints go once its `-userFile`s are open
#[derive(Debug)]
pub(crate) enum UserOutput {
    Console,
    File(Arc<OpenedFiles>),
}

impl UserOutput {
    /// A process may read or write any log, not just the print destination
    pub(crate) fn before_startup_process(&self) -> io::Result<()> {
        if let Self::File(files) = self {
            files.take()?;
        }
        Ok(())
    }

    /// TLC opens the log before startup. A model writer uses its own offset,
    /// leaving the log's cursor at zero for subsequent prints
    pub(crate) fn before_startup_write(&self, path: &Path) -> io::Result<()> {
        if let Self::File(files) = self {
            for opened in files.earlier.iter().chain([&files.last]) {
                if opened.matches(path) {
                    opened.take()?;
                }
            }
        }
        Ok(())
    }
}

/// An open `-userFile`, by whether what it took can be taken back
#[derive(Debug)]
enum UserFile {
    /// A regular file, which a failed write or commit leaves as it was before
    Regular(File),
    /// A pipe or a device, which keeps every byte it took
    Stream(File),
}

impl UserFile {
    /// Empties a regular file
    fn empty(&self) -> io::Result<()> {
        match self {
            Self::Regular(file) => file.set_len(0),
            Self::Stream(_) => Ok(()),
        }
    }

    fn new(file: File) -> io::Result<Self> {
        Ok(if file.metadata()?.is_file() {
            Self::Regular(file)
        } else {
            Self::Stream(file)
        })
    }

    /// Writes `prints` and runs `commit`, so that a failure of either leaves none of `prints`
    /// in a regular file and `commit` does not run once writing them failed. A stream takes
    /// them after `commit`, which a write that then fails cannot undo
    fn write<'a>(
        &self,
        prints: impl IntoIterator<Item = &'a Vec<String>>,
        commit: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<()> {
        match self {
            Self::Regular(file) => {
                let mut file: &File = file;
                let start = file.stream_position()?;
                let Err(error) = write_prints(file, prints).and_then(|()| commit()) else {
                    return Ok(());
                };
                match file
                    .set_len(start)
                    .and_then(|()| file.seek(SeekFrom::Start(start)))
                {
                    Ok(_) => Err(error),
                    Err(e) => Err(io::Error::new(
                        error.kind(),
                        format!("{error}; cannot restore the user output log file: {e}"),
                    )),
                }
            }
            Self::Stream(file) => {
                commit()?;
                write_prints(file, prints)
            }
        }
    }
}

fn write_prints<'a>(
    mut file: &File,
    prints: impl IntoIterator<Item = &'a Vec<String>>,
) -> io::Result<()> {
    for p in prints {
        writeln!(file, "{}", print_text(p))?;
    }
    file.flush()
}

pub(crate) struct Printer {
    pub(crate) simulation_seed: Option<i64>,
    pub(crate) stream: Stream,
    user: UserLog,
    pub(crate) workers: u32,
    pub(crate) dfid: Option<u32>,
    defer_init: bool,
    /// Whether TLC's own warnings are shown
    pub(crate) warn: bool,
    /// The options that were ignored, with why
    pub(crate) warnings: Vec<(String, &'static str)>,
    pub(crate) started: Instant,
    /// Whether a warning of TLC's own has been printed, after the first of which TLC's plain
    /// output no longer says how to turn warnings off
    pub(crate) warned: AtomicBool,
    /// What live progress already showed of the check's transcript, which comes once
    live: Mutex<LiveTranscript>,
}

impl Printer {
    pub(super) fn new(
        tool: bool,
        user: Option<UserFiles>,
        request: &crate::request::Request,
        warnings: Vec<(String, &'static str)>,
    ) -> Self {
        let opts = &request.options;
        let stream = Stream::new(tool);
        let warn = opts.after_assigned != AfterAssigned::Walk;
        Self {
            stream,
            simulation_seed: None,
            user: user.map_or(UserLog::Console, UserLog::Named),
            workers: opts.workers,
            dfid: match request.mode {
                crate::request::Mode::Dfid(n) => Some(n.get()),
                _ => None,
            },
            defer_init: opts.continue_search,
            warn,
            warnings,
            started: Instant::now(),
            warned: AtomicBool::new(false),
            live: Mutex::default(),
        }
    }

    /// Whether its messages are framed, as under `-tool`
    pub(crate) fn framed(&self) -> bool {
        self.stream.framed()
    }

    /// What live progress already showed
    pub(crate) fn live(&self) -> LiveTranscript {
        *self.shown()
    }

    fn shown(&self) -> MutexGuard<'_, LiveTranscript> {
        self.live.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether the spec's prints go to standard output
    pub(crate) fn prints_to_console(&self) -> bool {
        matches!(self.user, UserLog::Console)
    }

    /// Opens the `-userFile`s, once the command has passed the checks that can stop it before
    /// it runs, so one that names a file TLC could not create stops here
    pub(crate) fn open_user_files(&mut self) -> Result<UserOutput, ExitCode> {
        let UserLog::Named(files) = &self.user else {
            return Ok(UserOutput::Console);
        };
        match OpenedFiles::open(files) {
            Ok(files) => {
                let files = Arc::new(files);
                self.user = UserLog::Open(Arc::clone(&files));
                Ok(UserOutput::File(files))
            }
            Err(_) => Err(bad_command(
                self.stream.framed(),
                &super::ArgError::Tlc("Failed to create user output log file.".into()),
            )),
        }
    }

    /// Commits the check's other writes with the prints the `-userFile` has yet to take, which a
    /// regular file keeps only when `commit` succeeds
    pub(crate) fn commit_user(
        &self,
        transcript: &OrderedTranscript<'_>,
        commit: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<()> {
        let UserLog::Open(files) = &self.user else {
            return commit();
        };
        let rest = self.live().rest_prints(transcript);
        files.take()?.write(rest, commit)
    }

    /// Writes what the spec printed to the `-userFile`, which stays as it was where that is
    /// nothing
    pub(crate) fn write_user(&self, prints: &[&Vec<String>]) -> io::Result<()> {
        match &self.user {
            UserLog::Open(files) if !prints.is_empty() => {
                files.take()?.write(prints.iter().copied(), || Ok(()))
            }
            UserLog::Open(_) | UserLog::Console | UserLog::Named(_) => Ok(()),
        }
    }

    /// Empties the `-userFile`s for a stop that is TLC's own
    pub(crate) fn take_user_files(&self) -> io::Result<()> {
        match &self.user {
            UserLog::Open(files) => files.take().map(drop),
            UserLog::Console | UserLog::Named(_) => Ok(()),
        }
    }
}

/// Shows a search's progress among TLC's messages, after those before the search, which give
/// what startup printed (`startup`) and found
pub(crate) fn live(
    printer: &Arc<Printer>,
    startup: PrintLog,
    messages: CheckMessages,
) -> (Box<dyn Render>, Cadence) {
    let cadence = Cadence::from_env(Cadence {
        first: Duration::from_secs(3),
        every: Duration::from_secs(60),
    });
    let live = Progress {
        printer: Arc::clone(printer),
        startup,
        messages,
    };
    (Box::new(live), cadence)
}

/// `warpspec tlc`'s progress on standard output, in TLC's order: the messages before the
/// search with the first report, the count of initial states once it is known, then a progress
/// message a report
struct Progress {
    printer: Arc<Printer>,
    startup: PrintLog,
    messages: CheckMessages,
}

impl Progress {
    /// Shows the messages before the search, which the answer then leaves out; false where the
    /// `-userFile` took none of them, which the answer reports
    fn open(&self, live: &mut LiveTranscript, engine: &str) -> bool {
        let p = &self.printer;
        let explores = match p.simulation_seed {
            Some(_) => Explores::Walks,
            None => Explores::Graph,
        };
        let Ok(opening) = OrderedTranscript::before_search(&self.startup, &self.messages, explores)
        else {
            return false;
        };
        let printed: Vec<_> = opening.prints().collect();
        if p.write_user(&printed).is_err() {
            return false;
        }
        let stale: Vec<_> = crate::pcal::check_stale_files(&self.messages.modules)
            .into_iter()
            .map(|(_, _, message)| message)
            .collect();
        Tlc(p).head(&opening, &stale, engine);
        live.show(&opening);
        true
    }
}

impl Render for Progress {
    fn render(&mut self, search: &Search, counts: &Snapshot, tick: &Tick) {
        let p = &self.printer;
        let s = p.stream;
        let mut live = p.shown();
        if !live.started() && !self.open(&mut live, search.engine) {
            return;
        }
        if let Some(notice) = &tick.notice {
            s.notice(notice);
        }
        let init = match *counts {
            Snapshot::Bfs {
                init,
                init_generated,
                ..
            } => init.zip(init_generated),
            Snapshot::Dfid { init, .. } => Some((init, init)),
            // a walk can start from every initial state it generated
            Snapshot::Simulate { init, .. } => init.map(|n| (n, n)),
        };
        // continued initial violations come from the finished transcript, before these totals
        if !p.defer_init
            && let Some((distinct, generated)) = init
            && live.count_init()
        {
            let count = InitCount {
                generated,
                distinct,
            };
            if p.dfid.is_some() {
                s.dfid_init(count);
            } else {
                if matches!(counts, Snapshot::Simulate { .. }) {
                    s.simulation_init(generated);
                }
                s.init(count);
            }
        }
        match *counts {
            Snapshot::Bfs {
                depth,
                generated,
                distinct,
                queue,
                ..
            } if p.dfid.is_none() => {
                let (generated_rate, distinct_rate) = tick.rates(counts);
                let rate = |count, a_second| Rate { count, a_second };
                s.searching(
                    depth,
                    queue,
                    [
                        rate(generated, generated_rate),
                        rate(distinct, distinct_rate),
                    ],
                );
            }
            Snapshot::Bfs {
                generated,
                distinct,
                ..
            }
            | Snapshot::Dfid {
                generated,
                distinct,
                ..
            } => s.dfid_progress(generated, distinct),
            Snapshot::Simulate {
                generated, traces, ..
            } => s.walking(traces, generated),
        }
        let _ = io::stdout().flush();
    }

    fn note(&mut self, text: &str) {
        self.printer.stream.notice(text);
    }

    fn finish(&mut self, restart: Option<String>) {
        if let Some(notice) = restart {
            self.note(&notice);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failed_commit_keeps_what_the_user_file_already_held() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("prints.log");
        let user = UserFile::new(File::create(&path).unwrap()).unwrap();
        let line = |s: &str| vec![vec![s.to_owned()]];
        let text = || std::fs::read_to_string(&path).unwrap();

        user.write(&line("startup"), || Ok(())).unwrap();
        let failed = user.write(&line("search"), || {
            assert_eq!(text(), "startup\nsearch\n");
            Err(io::Error::other("no room"))
        });
        assert_eq!(failed.unwrap_err().to_string(), "no room");
        assert_eq!(text(), "startup\n");
        user.write(&line("next"), || Ok(())).unwrap();
        assert_eq!(text(), "startup\nnext\n");
    }
}
