//! The zero-rustc runner run inside `warpspec` itself rather than as a `warpspec __runner`
//! child: the host drivers search the model Cranelift compiled (or the code cache held) in
//! this process, with their stdout and stderr captured at the file descriptors, so the check
//! reads exactly what the child would have printed
//!
//! - the drivers' JSON, their log and any `Print` or `PrintT` output are captured whole, as
//!   the child's pipes were, and the run passes when the drivers return 0, as the child's
//!   exit status did
//! - an error prints as the child printed it, a color-eyre report after `Error:`, and a panic
//!   through color-eyre's panic hook, which is this process's only while the drivers run
//! - Ctrl-C, SIGTERM and the rest kill `warpspec` itself, as they killed the child and then
//!   `warpspec` (`crate::proc`); a run that saves checkpoints, which pauses on them instead,
//!   still runs as a child, as does every run off Unix and every run with
//!   `WARPSPEC_ISOLATE_RUNNER=1`
//!
//! Capturing swaps file descriptors 1 and 2 for pipes, so nothing else in this process may
//! print to them while the drivers run; `warpspec check` prints nothing until the run ends, but
//! for live progress, which the drivers hand over through a hook rather than as lines on their
//! stderr, and which the reporter writes through [`own_stdout`] and [`own_stderr`]

use std::ffi::OsString;
use std::io::Write;
use std::path::Path;

use super::code_cache::CodeCache;
use super::jit;
use crate::runner::ZeroModel;

/// The variable that keeps the runner in a child process of its own
pub const ENV_ISOLATE: &str = "WARPSPEC_ISOLATE_RUNNER";

/// What the drivers printed, and whether the run passed, as a child's exit status says
pub struct Captured {
    pub success: bool,
    pub summary: Option<warpspec_abi::wire::RunnerSummary>,
    pub stdout: String,
    pub stderr: String,
}

/// Whether this platform and environment run the zero-rustc runner in this process
pub fn available() -> bool {
    cfg!(unix) && std::env::var_os(ENV_ISOLATE).is_none_or(|v| v.is_empty() || v == "0")
}

/// Gives this process the `RUST_LIB_BACKTRACE=0` a runner child is started with
/// (`runner::command`), where the drivers may run in it. The host makes an eyre report as a
/// search stops on a violation, before its trace pauses the progress clock, and the drivers'
/// color-eyre hook resolves a backtrace into each report `RUST_BACKTRACE` asks one for, which
/// takes seconds in a debug build. A panic still reads `RUST_BACKTRACE`
///
/// # Safety
/// No other thread may be running, as for [`std::env::set_var`]
pub unsafe fn take_runner_env() {
    if available() {
        // SAFETY: the caller's contract
        unsafe { std::env::set_var("RUST_LIB_BACKTRACE", "0") };
    }
}

/// Runs the drivers in this process with `args`, the runner's command line after the
/// program name, over `model`, with the code cache at `cache` when there is one. An error
/// means the run never started, so it may still run as a child
pub fn run(
    model: &ZeroModel,
    cache: Option<&Path>,
    args: Vec<OsString>,
) -> std::io::Result<Captured> {
    let capture = capture::Capture::start()?;
    // the guards go before the capture finishes, the progress hook first; scoped rather than
    // dropped by name, since off Unix the signal guard holds nothing to drop
    let ran = {
        let _file_size = capture::FileSizeSignal::ignore();
        let _progress = Progress::hook();
        let (model, cache) = (model.clone(), cache.map(Path::to_path_buf));
        std::thread::Builder::new()
            .name("runner".into())
            // as a runner's main thread has, and more: the drivers recurse as the model nests
            .stack_size(64 << 20)
            .spawn(move || drivers(&model, cache.as_deref(), args))
            .and_then(|t| {
                t.join()
                    .map_err(|_| std::io::Error::other("the runner thread panicked"))
            })
    };
    let (stdout, stderr) = capture.finish()?;
    let (success, summary) = ran?;
    Ok(Captured {
        success,
        summary,
        stdout: String::from_utf8_lossy(&stdout).into_owned(),
        stderr: String::from_utf8_lossy(&stderr).into_owned(),
    })
}

/// The drivers' counts handed to the progress meter while they run, as a runner child's
/// progress lines are when the meter is on; none of an earlier run carries over
struct Progress;

impl Progress {
    fn hook() -> Self {
        warpspec_host::progress::reset();
        if crate::progress::active() {
            warpspec_host::progress::set_hook(Some(crate::progress::from_drivers));
        }
        Progress
    }
}

impl Drop for Progress {
    fn drop(&mut self) {
        warpspec_host::progress::set_hook(None);
    }
}

/// This process's own stdout, which the drivers' capture does not take while they run
pub fn own_stdout() -> Box<dyn Write> {
    capture::own(1).unwrap_or_else(|| Box::new(std::io::stdout()))
}

/// This process's own stderr, which the drivers' capture does not take while they run
pub fn own_stderr() -> Box<dyn Write> {
    capture::own(2).unwrap_or_else(|| Box::new(std::io::stderr()))
}

/// Installs the model and runs the drivers, printing an error or a panic as the runner
/// process does; whether the run passed
fn drivers(
    model: &ZeroModel,
    cache: Option<&Path>,
    args: Vec<OsString>,
) -> (bool, Option<warpspec_abi::wire::RunnerSummary>) {
    let mut summary = None;
    let (panic_hook, eyre_hook) = color_eyre::config::HookBuilder::default().into_hooks();
    // the first run installs it; it only formats reports, which nothing else in `warpspec`
    // prints with `{:?}`
    let _ = eyre_hook.install();
    let ours = std::panic::take_hook();
    std::panic::set_hook(panic_hook.into_panic_hook());
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(
        || -> color_eyre::Result<u8> {
            let code = cache
                .map(CodeCache::new)
                .transpose()
                .map_err(|e| color_eyre::eyre::eyre!(e))?;
            let installing = std::time::Instant::now();
            jit::install(&model.model, &model.description, code.as_ref())?;
            // a runner child installs before its search too, but in the time it takes to start
            // and before the first progress line it writes; the drivers here count from now
            crate::progress::not_searching(installing.elapsed());
            let argv = std::iter::once(OsString::from("warpspec-runner")).chain(args);
            warpspec_host::embedded_with_summary::<super::NoModels, _, _>(argv, |s| {
                summary = Some(s)
            })
        },
    ));
    std::panic::set_hook(ours);
    let success = match run {
        Ok(Ok(code)) => code == 0,
        Ok(Err(e)) => {
            // as a `fn main() -> Result` runner prints its error
            eprintln!("Error: {e:?}");
            false
        }
        // the hook printed it
        Err(_) => false,
    };
    (success, summary)
}

#[cfg(unix)]
mod capture {
    use std::io::{self, Read, Write};
    use std::os::fd::{AsRawFd, FromRawFd, RawFd};
    use std::sync::{Mutex, PoisonError};
    use std::thread::JoinHandle;

    /// The descriptors 1 and 2 were before a capture took them, while it holds them
    static SAVED: Mutex<Option<[RawFd; 2]>> = Mutex::new(None);

    /// A writer to a copy of descriptor `fd` (1 or 2) as this process holds it apart from a
    /// capture: the one saved while a capture runs, else `fd` itself. Writing to a copy holds
    /// no lock, so a write that blocks on a full pipe never holds up a capture. None when no
    /// copy can be made
    pub(super) fn own(fd: RawFd) -> Option<Box<dyn Write>> {
        let copy = {
            let saved = SAVED.lock().unwrap_or_else(PoisonError::into_inner);
            let from = saved.map_or(fd, |s| s[fd as usize - 1]);
            // SAFETY: fcntl takes a descriptor only
            unsafe { libc::fcntl(from, libc::F_DUPFD_CLOEXEC, 3) }
        };
        if copy < 0 {
            return None;
        }
        // what this process buffered for its stdout goes first, wherever 1 points
        let _ = io::stdout().flush();
        // SAFETY: `copy` is a new descriptor that nothing else holds
        Some(Box::new(unsafe { std::fs::File::from_raw_fd(copy) }))
    }

    /// Descriptors 1 and 2 swapped for pipes, each drained by a thread of its own
    pub(super) struct Capture {
        /// The descriptors 1 and 2 were, to put back
        saved: [RawFd; 2],
        readers: Option<[JoinHandle<io::Result<Vec<u8>>>; 2]>,
    }

    impl Capture {
        pub(super) fn start() -> io::Result<Self> {
            io::stdout().flush()?;
            // held across the swap, so a writer to this process's own descriptors finds either
            // both as they were or both saved
            let mut saved = SAVED.lock().unwrap_or_else(PoisonError::into_inner);
            let (out_fd, out) = swap(1)?;
            let (err_fd, err) = match swap(2) {
                Ok(x) => x,
                Err(e) => {
                    // restore takes the lock itself
                    drop(saved);
                    restore(&[out_fd]);
                    return Err(e);
                }
            };
            *saved = Some([out_fd, err_fd]);
            drop(saved);
            Ok(Capture {
                saved: [out_fd, err_fd],
                readers: Some([out, err]),
            })
        }

        /// Puts the descriptors back, closing the pipes, and gives what each held
        pub(super) fn finish(mut self) -> io::Result<(Vec<u8>, Vec<u8>)> {
            let _ = io::stdout().flush();
            restore(&self.saved);
            self.saved = [-1; 2];
            let [o, e] = self.readers.take().expect("finished once");
            let join = |h: JoinHandle<io::Result<Vec<u8>>>| {
                h.join()
                    .map_err(|_| io::Error::other("an output reader panicked"))?
            };
            Ok((join(o)?, join(e)?))
        }
    }

    impl Drop for Capture {
        fn drop(&mut self) {
            if self.saved != [-1; 2] {
                let _ = io::stdout().flush();
                restore(&self.saved);
            }
        }
    }

    /// Points descriptor `fd` at a new pipe drained by a thread of its own: a copy of what
    /// `fd` was, and the thread
    fn swap(fd: RawFd) -> io::Result<(RawFd, JoinHandle<io::Result<Vec<u8>>>)> {
        let (mut r, w) = io::pipe()?;
        // SAFETY: fcntl takes a descriptor only
        let saved = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) };
        if saved < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: dup2 takes descriptors only, and on failure leaves `fd` as it was
        if unsafe { libc::dup2(w.as_raw_fd(), fd) } < 0 {
            let e = io::Error::last_os_error();
            // SAFETY: `saved` is the copy made above, which nothing else holds
            unsafe { libc::close(saved) };
            return Err(e);
        }
        // descriptor `fd` holds the pipe's write end now
        drop(w);
        let reader = std::thread::spawn(move || {
            let mut buf = Vec::new();
            r.read_to_end(&mut buf).map(|_| buf)
        });
        Ok((saved, reader))
    }

    /// SIGXFSZ ignored while the drivers run, so a write past the file size limit fails with
    /// EFBIG, which the drivers report as an error, instead of killing `warpspec` before it
    /// prints its report; a runner child, killed by it, is reported as stopped. The previous
    /// disposition comes back on drop, so a child started later gets it
    pub(super) struct FileSizeSignal(Option<libc::sigaction>);

    impl FileSizeSignal {
        pub(super) fn ignore() -> Self {
            // SAFETY: sigaction is filled in before use, and SIG_IGN runs no code
            unsafe {
                let mut ign: libc::sigaction = std::mem::zeroed();
                ign.sa_sigaction = libc::SIG_IGN;
                let mut old: libc::sigaction = std::mem::zeroed();
                let set = libc::sigaction(libc::SIGXFSZ, &ign, &mut old) == 0;
                FileSizeSignal(set.then_some(old))
            }
        }
    }

    impl Drop for FileSizeSignal {
        fn drop(&mut self) {
            if let Some(old) = &self.0 {
                // SAFETY: `old` is the disposition sigaction gave back
                unsafe { libc::sigaction(libc::SIGXFSZ, old, std::ptr::null_mut()) };
            }
        }
    }

    /// Puts each saved descriptor back as 1, then 2, and closes the copy, once writers to this
    /// process's own descriptors no longer take them
    fn restore(saved: &[RawFd]) {
        let mut held = SAVED.lock().unwrap_or_else(PoisonError::into_inner);
        *held = None;
        for (k, &s) in saved.iter().enumerate() {
            if s >= 0 {
                // SAFETY: `s` is the copy `start` made of descriptor k + 1
                unsafe {
                    libc::dup2(s, k as RawFd + 1);
                    libc::close(s);
                }
            }
        }
    }
}

#[cfg(not(unix))]
mod capture {
    use std::io;

    pub(super) struct Capture;

    impl Capture {
        pub(super) fn start() -> io::Result<Self> {
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "the runner runs in-process on Unix only",
            ))
        }

        pub(super) fn finish(self) -> io::Result<(Vec<u8>, Vec<u8>)> {
            Ok((Vec::new(), Vec::new()))
        }
    }

    pub(super) fn own(_: i32) -> Option<Box<dyn io::Write>> {
        None
    }

    pub(super) struct FileSizeSignal;

    impl FileSizeSignal {
        pub(super) fn ignore() -> Self {
            FileSizeSignal
        }
    }
}
