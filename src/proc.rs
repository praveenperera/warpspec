//! Child processes that die with `warpspec`: the generator, cargo and the runner
//!
//! `Command::output` leaves a child running when its parent dies, so a killed `warpspec`
//! would leave a runner spinning on every core. [`output`] runs the child instead as a
//! [`Group`]:
//!
//! - on Unix the child leads a process group of its own, so killing the group also takes
//!   cargo's rustc jobs, and the group is killed and reaped when the guard drops
//! - [`install_signal_handlers`] makes SIGINT, SIGTERM, SIGHUP and SIGQUIT kill the
//!   running groups before `warpspec` dies of the signal itself, since a child in its own
//!   group no longer gets the terminal's Ctrl-C or `Ctrl-\`. For the same reason SIGTSTP
//!   (Ctrl-Z) stops the running groups along with `warpspec`, and they continue when it does
//! - on Linux the child also asks the kernel for SIGKILL when `warpspec` dies
//!   (`PR_SET_PDEATHSIG`), which covers `kill -9`, where no handler runs. Only the child
//!   gets it: rustc jobs cargo started finish their crate and exit on their own
//! - on Windows the child is killed when the guard drops
//!
//! While a [`Deferred`] guard lives, a signal still kills the running groups, and a group
//! registered after it, as it was being spawned, but `warpspec` dies of it only when the guard
//! finishes, so it can first remove what a killed runner left

use std::io::{self, Read};
use std::process::{Child, Command, ExitStatus, Output, Stdio};
use std::sync::{Arc, Mutex, PoisonError};

/// A running child that is killed, with everything it started on Unix, unless it was
/// waited for
pub struct Group {
    child: Child,
    reaped: bool,
}

impl Group {
    /// Spawns `cmd` in a group of its own, registered for the signal handlers
    pub fn spawn(cmd: &mut Command) -> io::Result<Self> {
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

    /// Waits for the child to exit; the group's other processes stay running
    pub fn wait(&mut self) -> io::Result<ExitStatus> {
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

/// Stops the child an [`output_until`] runs from another thread: `cancel` kills its group at
/// once, and a child that starts after it is killed as it starts
#[derive(Clone, Debug, Default)]
pub struct Cancel(Arc<Mutex<Running>>);

#[derive(Debug, Default)]
struct Running {
    cancelled: bool,
    child: Option<Killer>,
}

impl Cancel {
    /// Whether the caller or its memory watchdog stopped this run
    pub(crate) fn cancelled(&self) -> bool {
        self.lock().cancelled
    }

    /// Kills the running child's group, and any child started from now on
    pub fn cancel(&self) {
        let mut r = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        r.cancelled = true;
        if let Some(k) = r.child.take() {
            k.kill();
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Running> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The bytes the running child holds resident, where the system reports them (Linux),
    /// read under the lock that keeps the child from being reaped, so its id names it
    pub fn child_resident(&self) -> Option<u64> {
        let running = self.lock();
        let killer = running.child.as_ref()?;
        #[cfg(target_os = "linux")]
        {
            let statm = std::fs::read_to_string(format!("/proc/{}/statm", killer.0)).ok()?;
            let pages: u64 = statm.split_whitespace().nth(1)?.parse().ok()?;
            // SAFETY: sysconf reads a configuration value and has no other effect
            let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
            pages.checked_mul(u64::try_from(page).ok()?)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = killer;
            None
        }
    }
}

/// What kills a running child from another thread. It is set only between the spawn and the
/// moment the child's pipes close, and cleared under the lock before the child is reaped, so
/// it never names a reaped process whose id the system may have reused
#[derive(Debug)]
struct Killer(#[cfg_attr(not(any(unix, windows)), allow(dead_code))] usize);

impl Killer {
    fn of(child: &Child) -> Self {
        #[cfg(windows)]
        {
            use std::os::windows::io::AsRawHandle;
            Self(child.as_raw_handle() as usize)
        }
        #[cfg(not(windows))]
        Self(child.id() as usize)
    }

    fn kill(&self) {
        #[cfg(unix)]
        unix::kill_group(self.0 as u32);
        #[cfg(windows)]
        // SAFETY: the handle is the child's own, open until it is reaped, which the lock that
        // holds this rules out
        unsafe {
            windows_sys::Win32::System::Threading::TerminateProcess(self.0 as _, 1);
        }
    }
}

/// Clears what kills the child from `Cancel` when dropped, before the child is reaped
struct Armed<'a>(Option<&'a Cancel>);

impl Drop for Armed<'_> {
    fn drop(&mut self) {
        if let Some(c) = self.0 {
            c.lock().child = None;
        }
    }
}

/// `cmd.output()`, with the child run as a [`Group`] so it cannot outlive `warpspec`.
/// Stdin is null, as `Command::output` leaves it
pub fn output(cmd: &mut Command) -> io::Result<Output> {
    output_with_id(cmd).map(|(_, out)| out)
}

/// `output`, unless `cancel` stops the child first
pub fn output_until(cmd: &mut Command, cancel: &Cancel) -> io::Result<Output> {
    run(cmd, Some(cancel), None).map(|(_, out)| out)
}

/// `output`, with the child's process id
pub fn output_with_id(cmd: &mut Command) -> io::Result<(u32, Output)> {
    run(cmd, None, None)
}

/// Takes a line of a child's stderr as it arrives, true when it consumed the line, which then
/// stays out of the stderr the caller gets
pub type LineFilter = fn(&str) -> bool;

/// `output_with_id`, with each line of the child's stderr offered to `filter` as it arrives
pub fn output_filtered(cmd: &mut Command, filter: LineFilter) -> io::Result<(u32, Output)> {
    run(cmd, None, Some(filter))
}

/// Reads `err` to its end, keeping the lines `filter` does not consume
pub fn read_stderr(mut err: impl Read, filter: Option<LineFilter>) -> io::Result<Vec<u8>> {
    use std::io::BufRead;
    let mut buf = Vec::new();
    let Some(filter) = filter else {
        err.read_to_end(&mut buf)?;
        return Ok(buf);
    };
    let mut lines = io::BufReader::new(err);
    let mut line = Vec::new();
    loop {
        line.clear();
        if lines.read_until(b'\n', &mut line)? == 0 {
            return Ok(buf);
        }
        let consumed =
            std::str::from_utf8(&line).is_ok_and(|l| filter(l.trim_end_matches(['\n', '\r'])));
        if !consumed {
            buf.extend_from_slice(&line);
        }
    }
}

/// `child.wait_with_output()`, with each line of its stderr offered to `filter`
pub fn wait_filtered(mut child: Child, filter: Option<LineFilter>) -> io::Result<Output> {
    let mut out = child.stdout.take().expect("stdout is piped");
    let err = child.stderr.take().expect("stderr is piped");
    let stderr = std::thread::spawn(move || read_stderr(err, filter));
    let mut stdout = Vec::new();
    out.read_to_end(&mut stdout)?;
    let stderr = stderr
        .join()
        .map_err(|_| io::Error::other("the stderr reader panicked"))??;
    let status = child.wait()?;
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}

fn run(
    cmd: &mut Command,
    cancel: Option<&Cancel>,
    filter: Option<LineFilter>,
) -> io::Result<(u32, Output)> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut group = Group::spawn(cmd)?;
    // declared after the group, so on every return it disarms before the group is reaped
    let armed = Armed(cancel);
    if let Some(c) = cancel {
        let mut r = c.lock();
        if r.cancelled {
            // the guard kills and reaps it
            return Err(io::Error::new(io::ErrorKind::Interrupted, "cancelled"));
        }
        r.child = Some(Killer::of(&group.child));
    }
    let mut out = group.child.stdout.take().expect("stdout is piped");
    let err = group.child.stderr.take().expect("stderr is piped");
    // both pipes drain at once, or a child that fills one blocks on it forever
    let stderr = std::thread::spawn(move || read_stderr(err, filter));
    let mut stdout = Vec::new();
    out.read_to_end(&mut stdout)?;
    let stderr = stderr
        .join()
        .map_err(|_| io::Error::other("the stderr reader panicked"))??;
    // a child may close its pipes and run on, so it stays cancellable until it exits. On Unix
    // it is disarmed after the exit but before the reap, while its id cannot name another
    // process; on Windows the child's handle keeps the process until the guard drops
    #[cfg(unix)]
    unix::await_exit(group.child.id())?;
    #[cfg(not(unix))]
    let status = group.wait()?;
    drop(armed);
    #[cfg(unix)]
    let status = group.wait()?;
    Ok((
        group.child.id(),
        Output {
            status,
            stdout,
            stderr,
        },
    ))
}

/// Holds off `warpspec`'s death from SIGINT, SIGTERM, SIGHUP or SIGQUIT until `finish`, while
/// the signal still kills the running groups
pub struct Deferred(());

impl Deferred {
    /// Starts the hold, which ends, dying of a signal that came during it, when the guard drops
    pub fn start() -> Self {
        #[cfg(unix)]
        unix::defer(true);
        Self(())
    }

    /// Whether a signal came during the hold, which ending it dies of
    pub fn signalled(&self) -> bool {
        #[cfg(unix)]
        return unix::held();
        #[cfg(not(unix))]
        false
    }

    /// Ends the hold now, from any thread: dies of the signal that came during it, if one did
    pub fn end(&self) {
        #[cfg(unix)]
        unix::defer(false);
    }
}

impl Drop for Deferred {
    fn drop(&mut self) {
        #[cfg(unix)]
        unix::defer(false);
    }
}

/// A process group a caller spawned with its own setup (the checkpointing runner, whose
/// SIGINT and SIGTERM `crate::pause` passes on), registered for the signal handlers so that
/// SIGHUP and SIGQUIT still kill it, and SIGTSTP stops it, until the guard drops
pub struct Registered(#[cfg_attr(not(unix), allow(dead_code))] u32);

impl Registered {
    /// Registers the group the child `pid` leads
    pub fn new(pid: u32) -> Self {
        #[cfg(unix)]
        unix::register(pid);
        Self(pid)
    }
}

impl Drop for Registered {
    fn drop(&mut self) {
        #[cfg(unix)]
        unix::unregister(self.0);
    }
}

/// Makes SIGINT, SIGTERM, SIGHUP and SIGQUIT kill every running child group before
/// `warpspec` dies of the signal, so its exit status still tells the shell which signal it was, and
/// SIGTSTP stop the groups with `warpspec` until it continues. A no-op off Unix
pub fn install_signal_handlers() {
    #[cfg(unix)]
    unix::install();
}

#[cfg(unix)]
mod unix {
    use std::os::unix::process::CommandExt;
    use std::process::Command;
    use std::sync::atomic::{AtomicI32, Ordering};

    /// The process groups running now; spare slots allow concurrent tracked children (such as
    /// speculative generation alongside an in-process `IOExec` command)
    static GROUPS: [AtomicI32; 16] = [const { AtomicI32::new(0) }; 16];

    /// Whether a `Deferred` holds off dying of a signal, and the signal it held off, or 0
    static DEFER: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    static HELD: AtomicI32 = AtomicI32::new(0);

    const SIGNALS: [libc::c_int; 4] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT];

    /// Sends `sig` to every running group
    fn signal_groups(sig: libc::c_int) {
        for slot in &GROUPS {
            let pid = slot.load(Ordering::SeqCst);
            if pid > 0 {
                // SAFETY: kill is async-signal-safe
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
        // SAFETY: the closure calls only async-signal-safe functions (setpgid, prctl,
        // getppid, sigprocmask, raise) between fork and exec
        unsafe {
            cmd.pre_exec(move || {
                if libc::setpgid(0, 0) != 0 {
                    return Err(std::io::Error::last_os_error());
                }

                #[cfg(target_os = "linux")]
                {
                    // the kernel sends this when the thread that forked exits, which in
                    // warpspec is the main thread, so in effect when warpspec exits
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL as libc::c_ulong) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }

                    // warpspec died before the prctl took hold, so nothing would kill this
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

        // a signal held off before this group was registered, as it was being spawned, found
        // no group to kill; the handler marks it held before it looks, so one of the two
        // sees the other
        if HELD.load(Ordering::SeqCst) != 0 {
            kill_group(pid);
        }
    }

    pub(super) fn unregister(pid: u32) {
        let pid = pid as i32;
        for slot in &GROUPS {
            let _ = slot.compare_exchange(pid, 0, Ordering::SeqCst, Ordering::SeqCst);
        }
    }

    /// Waits for the child `pid` to exit, leaving it unreaped
    pub(super) fn await_exit(pid: u32) -> std::io::Result<()> {
        loop {
            // SAFETY: an all-zero siginfo_t is valid, and waitid only writes it
            let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
            // SAFETY: `info` is a valid siginfo_t, and WNOWAIT leaves the child to be reaped
            let r = unsafe {
                libc::waitid(
                    libc::P_PID,
                    pid as libc::id_t,
                    &mut info,
                    libc::WEXITED | libc::WNOWAIT,
                )
            };
            if r == 0 {
                return Ok(());
            }
            let e = std::io::Error::last_os_error();
            if e.kind() != std::io::ErrorKind::Interrupted {
                return Err(e);
            }
        }
    }

    pub(super) fn kill_group(pid: u32) {
        // SAFETY: kill has no memory-safety preconditions; a negative pid names a group
        unsafe {
            libc::kill(-(pid as i32), libc::SIGKILL);
        }
    }

    extern "C" fn on_signal(sig: libc::c_int) {
        let defer = DEFER.load(Ordering::SeqCst);
        if defer {
            HELD.store(sig, Ordering::SeqCst);
        }
        signal_groups(libc::SIGKILL);
        if defer {
            return;
        }
        if sig == libc::SIGTERM {
            crate::progress::interrupt::write();
        }

        // die of the signal itself, so the shell sees 128 + sig
        // SAFETY: signal and raise are async-signal-safe
        unsafe {
            libc::signal(sig, libc::SIG_DFL);
            libc::raise(sig);
        }
    }

    extern "C" fn on_stop(_: libc::c_int) {
        // the groups are not in the terminal's foreground group, so Ctrl-Z reaches only
        // warpspec. SIGSTOP stops warpspec inside this handler until the shell's SIGCONT,
        // and then the groups continue with it
        signal_groups(libc::SIGSTOP);
        // SAFETY: raise is async-signal-safe
        unsafe {
            libc::raise(libc::SIGSTOP);
        }
        signal_groups(libc::SIGCONT);
    }

    pub(super) fn held() -> bool {
        HELD.load(Ordering::SeqCst) != 0
    }

    /// Starts or ends a hold; ending one dies of the signal it held off
    pub(super) fn defer(on: bool) {
        DEFER.store(on, Ordering::SeqCst);
        if on {
            return;
        }

        let sig = HELD.swap(0, Ordering::SeqCst);
        if sig > 0 {
            // SAFETY: signal and raise have no memory-safety preconditions
            unsafe {
                libc::signal(sig, libc::SIG_DFL);
                libc::raise(sig);
            }
        }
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
                sa.sa_sigaction = handler as libc::sighandler_t;
                // a system call the stop interrupted, such as waiting on the cache lock,
                // resumes after `fg` as it would under the default action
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

    /// A process-wide Job Object with `KILL_ON_JOB_CLOSE`, so any child (and its descendants)
    /// dies when `warpspec.exe` exits or is terminated
    fn job() -> Option<usize> {
        static JOB: OnceLock<Option<usize>> = OnceLock::new();
        *JOB.get_or_init(|| {
            // SAFETY: null security attributes and name create an anonymous job object
            let handle = unsafe { CreateJobObjectW(std::ptr::null(), std::ptr::null()) };
            if handle.is_null() {
                return None;
            }
            let mut info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = unsafe { std::mem::zeroed() };
            info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            let ok = unsafe {
                SetInformationJobObject(
                    handle,
                    JobObjectExtendedLimitInformation,
                    (&raw const info).cast(),
                    std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
                )
            };
            if ok == 0 {
                unsafe {
                    CloseHandle(handle);
                }
                return None;
            }
            Some(handle as usize)
        })
    }

    pub(super) fn assign_to_job(child: &Child) {
        let Some(job) = job() else {
            return;
        };
        // SAFETY: both handles are valid (job lives for the process; child handle is open)
        unsafe {
            let _ = AssignProcessToJobObject(job as HANDLE, child.as_raw_handle() as HANDLE);
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn output_matches_command_output() {
        let out = output(Command::new("sh").args(["-c", "echo out; echo err >&2; exit 3"]))
            .expect("run sh");
        assert_eq!(out.stdout, b"out\n");
        assert_eq!(out.stderr, b"err\n");
        assert_eq!(out.status.code(), Some(3));
    }

    /// A cancel kills the running child at once, and one started after it never runs
    #[test]
    fn a_cancel_stops_the_child_at_once() {
        let cancel = Cancel::default();
        let start = std::time::Instant::now();
        let out = std::thread::scope(|s| {
            let run =
                s.spawn(|| output_until(Command::new("sh").args(["-c", "sleep 30"]), &cancel));
            // the child is armed only once spawned, so cancel once it has been
            while cancel.lock().child.is_none() {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            cancel.cancel();
            run.join().expect("the run")
        })
        .expect("the killed child's output");
        assert!(start.elapsed() < std::time::Duration::from_secs(10));
        assert_eq!(out.status.code(), None, "{:?}", out.status);
        assert!(cancel.lock().child.is_none());

        // a child that closes its pipes and runs on is still cancellable
        let late = Cancel::default();
        let start = std::time::Instant::now();
        let out = std::thread::scope(|s| {
            let run = s.spawn(|| {
                output_until(
                    Command::new("sh").args(["-c", "exec >/dev/null 2>&1; sleep 30"]),
                    &late,
                )
            });
            while late.lock().child.is_none() {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            // give the child time to close its pipes, so the run waits on its exit
            std::thread::sleep(std::time::Duration::from_millis(200));
            late.cancel();
            run.join().expect("the run")
        })
        .expect("the killed child's output");
        assert!(start.elapsed() < std::time::Duration::from_secs(10));
        assert_eq!(out.status.code(), None, "{:?}", out.status);

        let e = output_until(Command::new("sh").args(["-c", "sleep 30"]), &cancel).unwrap_err();
        assert_eq!(e.kind(), io::ErrorKind::Interrupted);
        assert!(start.elapsed() < std::time::Duration::from_secs(10));
    }

    #[test]
    fn dropping_a_group_kills_its_grandchildren() {
        let (group, sleep) = spawn_sleeper();
        // SAFETY: getpgid has no memory-safety preconditions
        assert_eq!(unsafe { libc::getpgid(sleep) }, group.child.id() as i32);
        drop(group);
        assert_dies(sleep);
    }

    /// Whether `pid` runs; a zombie does not, as an init that never reaps may leave one
    fn alive(pid: i32) -> bool {
        #[cfg(target_os = "linux")]
        if let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) {
            return !stat
                .rsplit_once(") ")
                .is_some_and(|(_, rest)| rest.starts_with('Z') || rest.starts_with('X'));
        }
        // SAFETY: kill with signal 0 only checks that the process exists
        unsafe { libc::kill(pid, 0) == 0 }
    }

    fn assert_dies(pid: i32) {
        let start = std::time::Instant::now();
        while alive(pid) {
            assert!(
                start.elapsed() < std::time::Duration::from_secs(5),
                "{pid} outlived its group"
            );
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
    }

    /// Set in the copy of this test binary that `a_signal_kills_the_running_groups` runs
    const SIGNAL_CHILD: &str = "WARPSPEC_PROC_SIGNAL_CHILD";

    /// The background sleep of a shell `Group::spawn` started, by pid
    fn spawn_sleeper() -> (Group, i32) {
        let mut cmd = Command::new("sh");
        // no inherited pipe, which would hold a reader of this process's output open
        // until the sleep ends by itself
        cmd.args(["-c", "sleep 30 & echo $!; wait"])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        let mut group = Group::spawn(&mut cmd).expect("spawn sh");
        let mut line = String::new();
        {
            use std::io::BufRead;
            let out = group.child.stdout.take().expect("piped");
            std::io::BufReader::new(out)
                .read_line(&mut line)
                .expect("read the pid");
        }
        (group, line.trim().parse().expect("a pid"))
    }

    #[test]
    fn a_signal_kills_the_running_groups() {
        use std::os::unix::process::ExitStatusExt;

        if let Some(sig) = std::env::var(SIGNAL_CHILD)
            .ok()
            .and_then(|s| s.parse().ok())
        {
            // the copy: a sleep in a running group, then the signal; the sleep is a
            // grandchild, so only the handler's group kill ends it. A shell without job
            // control starts background commands with SIGINT ignored, which the handlers
            // keep, so the copy starts from the default
            // SIGQUIT's default also dumps core, which the copy has no use for
            // SAFETY: signal and setrlimit have no memory-safety preconditions
            unsafe {
                libc::signal(sig, libc::SIG_DFL);
                let none = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                libc::setrlimit(libc::RLIMIT_CORE, &none);
            }
            install_signal_handlers();
            let (_group, sleep) = spawn_sleeper();
            println!("sleep {sleep}");
            // SAFETY: raise has no memory-safety preconditions
            unsafe {
                libc::raise(sig);
            }
            unreachable!("the signal ends the process");
        }

        for sig in [libc::SIGTERM, libc::SIGINT, libc::SIGHUP, libc::SIGQUIT] {
            let out = Command::new(std::env::current_exe().expect("the test binary"))
                .args([
                    "--exact",
                    "proc::tests::a_signal_kills_the_running_groups",
                    "--nocapture",
                ])
                .env(SIGNAL_CHILD, sig.to_string())
                .output()
                .expect("run the copy");
            let text = String::from_utf8_lossy(&out.stdout);
            assert_eq!(out.status.signal(), Some(sig), "{text}");
            let sleep: i32 = text
                .lines()
                .find_map(|l| l.strip_prefix("sleep "))
                .and_then(|p| p.parse().ok())
                .unwrap_or_else(|| panic!("no sleep pid in {text}"));
            assert_dies(sleep);
        }
    }

    /// Set in the copy of this test binary that `a_signal_held_before_a_spawn_kills_it` runs
    const HELD_CHILD: &str = "WARPSPEC_PROC_HELD_CHILD";

    #[test]
    fn a_signal_held_before_a_spawn_kills_it() {
        use std::os::unix::process::ExitStatusExt;

        if std::env::var_os(HELD_CHILD).is_some() {
            // the copy: SIGTERM comes while a `Deferred` holds it and before the child is
            // spawned, as when it lands mid-spawn, so no group is there to kill yet
            // SAFETY: signal has no memory-safety preconditions
            unsafe {
                libc::signal(libc::SIGTERM, libc::SIG_DFL);
            }
            install_signal_handlers();
            let deferred = Deferred::start();
            // SAFETY: raise has no memory-safety preconditions
            unsafe {
                libc::raise(libc::SIGTERM);
            }
            let start = std::time::Instant::now();
            let out = output(Command::new("sh").args(["-c", "sleep 30"])).expect("run sh");
            println!("ran {} ms, {:?}", start.elapsed().as_millis(), out.status);
            drop(deferred);
            unreachable!("the held signal ends the process");
        }

        let out = Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                "proc::tests::a_signal_held_before_a_spawn_kills_it",
                "--nocapture",
            ])
            .env(HELD_CHILD, "1")
            .output()
            .expect("run the copy");
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.signal(), Some(libc::SIGTERM), "{text}");
        let ms: u64 = text
            .lines()
            .find_map(|l| {
                l.strip_prefix("ran ")?
                    .split_once(" ms")
                    .map(|(m, _)| m.to_string())
            })
            .and_then(|m| m.parse().ok())
            .unwrap_or_else(|| panic!("no run time in {text}"));
        assert!(ms < 10_000, "the child ran {ms} ms after the signal");
    }

    /// Set in the copy of this test binary that `a_signal_kills_a_registered_group` runs
    const REGISTERED_CHILD: &str = "WARPSPEC_PROC_REGISTERED_CHILD";

    #[test]
    fn a_signal_kills_a_registered_group() {
        use std::os::unix::process::{CommandExt, ExitStatusExt};

        if std::env::var_os(REGISTERED_CHILD).is_some() {
            // the copy: a group spawned as the checkpointing runner is, outside `Group`, with
            // a background sleep in it, then SIGQUIT; only the handler's group kill ends it
            // SAFETY: signal and setrlimit have no memory-safety preconditions
            unsafe {
                libc::signal(libc::SIGQUIT, libc::SIG_DFL);
                let none = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                libc::setrlimit(libc::RLIMIT_CORE, &none);
            }
            install_signal_handlers();
            #[allow(
                clippy::zombie_processes,
                reason = "the copy dies of the signal while the child runs, and the handler kills it"
            )]
            let mut child = Command::new("sh")
                .args(["-c", "sleep 30 & echo $!; wait"])
                .process_group(0)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .expect("spawn sh");
            let _registered = Registered::new(child.id());
            let mut line = String::new();
            {
                use std::io::BufRead;
                let out = child.stdout.take().expect("piped");
                std::io::BufReader::new(out)
                    .read_line(&mut line)
                    .expect("read the pid");
            }
            println!("sleep {}", line.trim());
            // SAFETY: raise has no memory-safety preconditions
            unsafe {
                libc::raise(libc::SIGQUIT);
            }
            unreachable!("the signal ends the process");
        }

        let out = Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                "proc::tests::a_signal_kills_a_registered_group",
                "--nocapture",
            ])
            .env(REGISTERED_CHILD, "1")
            .output()
            .expect("run the copy");
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.signal(), Some(libc::SIGQUIT), "{text}");
        let sleep: i32 = text
            .lines()
            .find_map(|l| l.strip_prefix("sleep "))
            .and_then(|p| p.parse().ok())
            .unwrap_or_else(|| panic!("no sleep pid in {text}"));
        assert_dies(sleep);
    }

    /// Set in the copy of this test binary that `a_stop_resumes_a_blocked_call` runs
    #[cfg(target_os = "linux")]
    const STOP_CHILD: &str = "WARPSPEC_PROC_STOP_CHILD";

    #[cfg(target_os = "linux")]
    #[test]
    fn a_stop_resumes_a_blocked_call() {
        use std::io::{BufRead, Read, Write};

        if std::env::var_os(STOP_CHILD).is_some() {
            // the copy: blocked reading stdin when stopped and continued; the read must
            // finish with the parent's byte, not fail as interrupted
            install_signal_handlers();
            // SAFETY: gettid has no preconditions
            println!("ready {}", unsafe { libc::gettid() });
            let mut b = [0u8; 1];
            // SAFETY: b is a valid one-byte buffer
            let n = unsafe { libc::read(0, b.as_mut_ptr().cast(), 1) };
            let e = std::io::Error::last_os_error();
            println!("read {n} {e}");
            return;
        }

        let mut copy = Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                "proc::tests::a_stop_resumes_a_blocked_call",
                "--nocapture",
            ])
            .env(STOP_CHILD, "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("run the copy");
        let pid = copy.id() as i32;
        let mut out = std::io::BufReader::new(copy.stdout.take().expect("piped"));
        // the thread that blocks in read; the test harness runs it apart from the main one
        let tid: libc::c_long = loop {
            let mut line = String::new();
            assert_ne!(
                out.read_line(&mut line).expect("read the copy"),
                0,
                "no ready line"
            );
            if let Some((_, t)) = line.split_once("ready ") {
                break t.trim().parse().expect("a thread id");
            }
        };
        // the copy may still be on its way into read; a stop before it is harmless
        std::thread::sleep(std::time::Duration::from_millis(100));
        let state = |want: bool| {
            let start = std::time::Instant::now();
            loop {
                let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
                let stopped = stat
                    .rsplit_once(") ")
                    .is_some_and(|(_, r)| r.starts_with('T'));
                if stopped == want {
                    return;
                }
                assert!(
                    start.elapsed() < std::time::Duration::from_secs(5),
                    "{stat}"
                );
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
        };
        // Ctrl-Z as the kernel may deliver it, to the thread blocked in the system call
        // SAFETY: tgkill has no memory-safety preconditions
        unsafe { libc::syscall(libc::SYS_tgkill, pid as libc::c_long, tid, libc::SIGTSTP) };
        state(true);
        // SAFETY: kill has no memory-safety preconditions
        unsafe { libc::kill(pid, libc::SIGCONT) };
        state(false);
        copy.stdin
            .take()
            .expect("piped")
            .write_all(b"x")
            .expect("write to the copy");
        let mut rest = String::new();
        out.read_to_string(&mut rest).expect("read the copy");
        assert!(copy.wait().expect("wait for the copy").success(), "{rest}");
        assert!(rest.lines().any(|l| l.starts_with("read 1 ")), "{rest}");
    }
}
