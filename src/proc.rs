//! Child processes that die with `warpspec`
//!
//! `Command::output` leaves a child running when its parent dies, so a killed `warpspec`
//! would leave an `IOExec` command or helper spinning in the background. [`output`] runs the
//! child in its own process group (on Unix) or a kill-on-close job object (on Windows), and
//! [`install_signal_handlers`] forwards termination and stop signals to every running group
//! before `warpspec` dies of the signal itself. No destructor runs then, so the handler also
//! removes the spill directories of a search running in this process

use std::io::{self, Read};
use std::process::{Child, ChildStderr, ChildStdout, Command, ExitStatus, Output, Stdio};

/// A running child that is killed, with everything it started on Unix, unless waited for
pub(crate) struct Group {
    child: Child,
    reaped: bool,
}

impl Group {
    /// Spawns `cmd` in a tracked process group (Unix) or kill-on-close job object (Windows)
    pub(crate) fn spawn(cmd: &mut Command) -> io::Result<Self> {
        #[cfg(unix)]
        unix::prepare(cmd);
        let child = cmd.spawn()?;
        #[cfg(unix)]
        unix::register(child.id());
        #[cfg(windows)]
        windows::assign_to_job(&child);
        Ok(Self {
            child,
            reaped: false,
        })
    }

    /// Takes the child's piped stdout handle
    pub(crate) fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.child.stdout.take()
    }

    /// Takes the child's piped stderr handle
    pub(crate) fn take_stderr(&mut self) -> Option<ChildStderr> {
        self.child.stderr.take()
    }

    /// Waits for the child to exit and removes its process group from the active set
    pub(crate) fn wait(&mut self) -> io::Result<ExitStatus> {
        let status = self.child.wait()?;
        self.reaped = true;
        #[cfg(unix)]
        unix::unregister(self.child.id());
        Ok(status)
    }

    /// Drains piped stdout and stderr concurrently and waits for the child to exit
    pub(crate) fn wait_with_output(mut self) -> io::Result<Output> {
        let out = self.take_stdout();
        let err = self.take_stderr();
        // drain stdout and stderr concurrently so a child that fills either pipe never deadlocks;
        // use an unscoped thread for stderr so an error reading stdout drops `self` immediately
        // and kills the child group instead of blocking on stderr EOF
        let stderr = err.map(|mut err| {
            std::thread::spawn(move || {
                let mut buf = Vec::new();
                err.read_to_end(&mut buf).map(|_| buf)
            })
        });
        let mut stdout = Vec::new();
        if let Some(mut out) = out {
            out.read_to_end(&mut stdout)?;
        }
        let stderr = match stderr {
            Some(handle) => handle
                .join()
                .map_err(|_| io::Error::other("the stderr reader panicked"))??,
            None => Vec::new(),
        };
        let status = self.wait()?;
        Ok(Output {
            status,
            stdout,
            stderr,
        })
    }
}

impl Drop for Group {
    fn drop(&mut self) {
        if self.reaped {
            return;
        }
        #[cfg(unix)]
        {
            unix::kill_group(self.child.id());
            unix::unregister(self.child.id());
        }
        #[cfg(not(unix))]
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Runs `command` in a tracked process group and collects its output
pub fn output(command: &mut Command) -> io::Result<Output> {
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    Group::spawn(command)?.wait_with_output()
}

/// Kills every currently tracked child process group and removes this process's spill
/// directories, for a handler of a signal about to end the process (async-signal-safe)
#[cfg(unix)]
pub fn kill_running_groups() {
    unix::signal_groups(libc::SIGKILL);
    unix::remove_spill_dirs();
}

/// Makes SIGINT, SIGTERM, SIGHUP and SIGQUIT kill every running child group and remove the
/// spill directories before `warpspec` dies of the signal, and SIGTSTP stop the groups with
/// `warpspec` until it continues. A no-op off Unix
pub fn install_signal_handlers() {
    #[cfg(unix)]
    unix::install();
}

#[cfg(unix)]
mod unix {
    use std::os::unix::process::CommandExt;
    use std::process::Command;
    use std::sync::atomic::{AtomicI32, Ordering};

    /// The process groups running now; spare slots allow concurrent tracked children
    static GROUPS: [AtomicI32; 16] = [const { AtomicI32::new(0) }; 16];

    const SIGNALS: [libc::c_int; 4] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT];

    pub(super) fn signal_groups(sig: libc::c_int) {
        for slot in &GROUPS {
            let pid = slot.load(Ordering::SeqCst);
            if pid > 0 {
                // SAFETY: kill is async-signal-safe; a negative pid addresses the process group
                unsafe {
                    libc::kill(-pid, sig);
                }
            }
        }
    }

    pub(super) fn prepare(cmd: &mut Command) {
        #[cfg(target_os = "linux")]
        // SAFETY: getpid is async-signal-safe and runs before the fork
        let parent = unsafe { libc::getpid() };
        // SAFETY: the closure calls only async-signal-safe functions between fork and exec
        unsafe {
            cmd.pre_exec(move || {
                if libc::setpgid(0, 0) != 0 {
                    return Err(std::io::Error::last_os_error());
                }

                #[cfg(target_os = "linux")]
                {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL as libc::c_ulong) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        libc::raise(libc::SIGKILL);
                    }
                }

                // the child starts with no signal blocked, whatever its parent had
                let mut none: libc::sigset_t = std::mem::zeroed();
                libc::sigemptyset(&mut none);
                libc::sigprocmask(libc::SIG_SETMASK, &none, std::ptr::null_mut());
                Ok(())
            });
        }
    }

    pub(super) fn register(pid: u32) {
        let id = pid as i32;
        for slot in &GROUPS {
            if slot
                .compare_exchange(0, id, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok()
            {
                break;
            }
        }
    }

    pub(super) fn unregister(pid: u32) {
        let pid = pid as i32;
        for slot in &GROUPS {
            let _ = slot.compare_exchange(pid, 0, Ordering::SeqCst, Ordering::SeqCst);
        }
    }

    pub(super) fn kill_group(pid: u32) {
        // SAFETY: kill has no memory-safety preconditions; a negative pid names a group
        unsafe {
            libc::kill(-(pid as i32), libc::SIGKILL);
        }
    }

    /// Removes the spill directories this process made, waiting up to a second in all for
    /// another thread to finish making one or to unlink the file it just opened in one. If the
    /// signal interrupted the thread that was doing so, the wait runs out
    pub(super) fn remove_spill_dirs() {
        let mut waits = 0..200;
        for dir in warpspec_store::spill::live_dirs::close() {
            loop {
                let settled = dir.settled();
                // SAFETY: rmdir is async-signal-safe and the path is a C string that is never
                // freed
                let left = unsafe { libc::rmdir(dir.path().as_ptr()) } != 0 && not_empty();
                if (settled && !left) || waits.next().is_none() {
                    break;
                }
                // SAFETY: poll is async-signal-safe, and with no descriptors it only sleeps
                unsafe {
                    libc::poll(std::ptr::null_mut(), 0, 5);
                }
            }
        }
    }

    /// Whether the last call failed because a directory still holds a file
    fn not_empty() -> bool {
        // reads errno without allocating
        let errno = std::io::Error::last_os_error().raw_os_error();
        matches!(errno, Some(libc::ENOTEMPTY | libc::EEXIST))
    }

    extern "C" fn on_signal(sig: libc::c_int) {
        super::kill_running_groups();
        // die of the signal itself so the parent sees the exact terminating signal
        // SAFETY: signal and raise are async-signal-safe
        unsafe {
            libc::signal(sig, libc::SIG_DFL);
            libc::raise(sig);
        }
    }

    extern "C" fn on_stop(_: libc::c_int) {
        signal_groups(libc::SIGSTOP);
        // SAFETY: raise is async-signal-safe
        unsafe {
            libc::raise(libc::SIGSTOP);
        }
        signal_groups(libc::SIGCONT);
    }

    pub(super) fn install() {
        let handlers = SIGNALS
            .map(|sig| (sig, on_signal as extern "C" fn(libc::c_int)))
            .into_iter()
            .chain([(libc::SIGTSTP, on_stop as extern "C" fn(libc::c_int))]);
        for (sig, handler) in handlers {
            // SAFETY: the handlers call only async-signal-safe functions, and the zeroed
            // sigaction is filled in before use
            unsafe {
                let mut sa: libc::sigaction = std::mem::zeroed();
                sa.sa_sigaction = handler as *const () as libc::sighandler_t;
                sa.sa_flags = libc::SA_RESTART;
                libc::sigemptyset(&mut sa.sa_mask);
                // a signal ignored when warpspec started (nohup) stays ignored
                let mut old: libc::sigaction = std::mem::zeroed();
                if libc::sigaction(sig, std::ptr::null(), &mut old) == 0
                    && old.sa_sigaction == libc::SIG_IGN
                {
                    continue;
                }
                libc::sigaction(sig, &sa, std::ptr::null_mut());
            }
        }
    }
}

#[cfg(windows)]
mod windows {
    use std::os::windows::io::AsRawHandle;
    use std::process::Child;
    use std::sync::OnceLock;

    use windows_sys::Win32::Foundation::{CloseHandle, HANDLE};
    use windows_sys::Win32::System::JobObjects::{
        AssignProcessToJobObject, CreateJobObjectW, JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION, JobObjectExtendedLimitInformation,
        SetInformationJobObject,
    };

    struct Job(HANDLE);
    // SAFETY: Windows job object handles can be shared across threads for AssignProcessToJobObject
    unsafe impl Send for Job {}
    unsafe impl Sync for Job {}

    static JOB: OnceLock<Option<Job>> = OnceLock::new();

    fn job() -> Option<HANDLE> {
        JOB.get_or_init(|| unsafe {
            let h = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            if h.is_null() {
                return None;
            }
            let mut info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = std::mem::zeroed();
            info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            if SetInformationJobObject(
                h,
                JobObjectExtendedLimitInformation,
                std::ptr::from_ref(&info).cast(),
                std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
            ) == 0
            {
                CloseHandle(h);
                return None;
            }
            Some(Job(h))
        })
        .as_ref()
        .map(|j| j.0)
    }

    pub(super) fn assign_to_job(child: &Child) {
        if let Some(h) = job() {
            // SAFETY: both handles are valid OS handles
            unsafe {
                AssignProcessToJobObject(h, child.as_raw_handle());
            }
        }
    }
}
