//! Child processes that die with `warpspec`
//!
//! `Command::output` leaves a child running when its parent dies, so a killed `warpspec`
//! would leave an `IOExec` command or helper spinning in the background. [`output`] runs the
//! child in its own process group (on Unix) or a kill-on-close job object (on Windows), and
//! [`install_signal_handlers`] forwards termination and stop signals to every running group
//! before `warpspec` dies of the signal itself

use std::io::{self, Read};
use std::process::{Child, Command, ExitStatus, Output, Stdio};

/// A running child that is killed, with everything it started on Unix, unless waited for
struct Group {
    child: Child,
    reaped: bool,
}

impl Group {
    fn spawn(cmd: &mut Command) -> io::Result<Self> {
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

    fn wait(&mut self) -> io::Result<ExitStatus> {
        let status = self.child.wait()?;
        self.reaped = true;
        #[cfg(unix)]
        unix::unregister(self.child.id());
        Ok(status)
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
    let mut group = Group::spawn(command)?;
    let mut out = group.child.stdout.take().expect("stdout is piped");
    let mut err = group.child.stderr.take().expect("stderr is piped");
    // drain stdout and stderr concurrently so a child that fills either pipe never deadlocks
    let stderr = std::thread::spawn(move || {
        let mut buf = Vec::new();
        err.read_to_end(&mut buf).map(|_| buf)
    });
    let mut stdout = Vec::new();
    out.read_to_end(&mut stdout)?;
    let stderr = stderr
        .join()
        .map_err(|_| io::Error::other("the stderr reader panicked"))??;
    let status = group.wait()?;
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}

/// Kills every currently tracked child process group (async-signal-safe on Unix, no-op off Unix)
#[cfg(unix)]
pub fn kill_running_groups() {
    unix::signal_groups(libc::SIGKILL);
}

/// Makes SIGINT, SIGTERM, SIGHUP and SIGQUIT kill every running child group before `warpspec`
/// dies of the signal, and SIGTSTP stop the groups with `warpspec` until it continues. A no-op
/// off Unix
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

    extern "C" fn on_signal(sig: libc::c_int) {
        signal_groups(libc::SIGKILL);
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
