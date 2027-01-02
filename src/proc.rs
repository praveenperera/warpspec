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
        return Self::spawn_held(cmd, &unix::Spawning::start());
        #[cfg(not(unix))]
        {
            let child = cmd.spawn()?;
            #[cfg(windows)]
            windows::assign_to_job(&child);
            Ok(Self {
                child,
                reaped: false,
            })
        }
    }

    #[cfg(unix)]
    fn spawn_held(cmd: &mut Command, _: &unix::Spawning) -> io::Result<Self> {
        unix::prepare(cmd);
        let child = cmd.spawn()?;
        unix::register(child.id());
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
    unix::end_groups();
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
    use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};

    /// The process groups running now; spare slots allow concurrent tracked children
    static GROUPS: [AtomicI32; 16] = [const { AtomicI32::new(0) }; 16];

    const SIGNALS: [libc::c_int; 4] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT];

    /// The children being started, not yet in [`GROUPS`]
    static SPAWNING: AtomicI32 = AtomicI32::new(0);
    /// Whether the process is ending and may start no more children
    static ENDING: AtomicBool = AtomicBool::new(false);

    /// Keeps a signal from finding a child started but not yet tracked. This thread takes the
    /// signals only once the guard drops, and a handler on another thread waits for it
    pub(super) struct Spawning(libc::sigset_t);

    impl Spawning {
        pub(super) fn start() -> Self {
            // SAFETY: the zeroed sets are filled in before use
            let old = unsafe {
                let mut held: libc::sigset_t = std::mem::zeroed();
                let mut old: libc::sigset_t = std::mem::zeroed();
                libc::sigemptyset(&mut held);
                for sig in SIGNALS.into_iter().chain([libc::SIGTSTP]) {
                    libc::sigaddset(&mut held, sig);
                }
                libc::pthread_sigmask(libc::SIG_BLOCK, &held, &mut old);
                old
            };
            SPAWNING.fetch_add(1, Ordering::SeqCst);
            // the handler sets the flag before it reads the count, so one sees the other
            if ENDING.load(Ordering::SeqCst) {
                SPAWNING.fetch_sub(1, Ordering::SeqCst);
                loop {
                    std::thread::park();
                }
            }
            Self(old)
        }
    }

    impl Drop for Spawning {
        fn drop(&mut self) {
            SPAWNING.fetch_sub(1, Ordering::SeqCst);
            // SAFETY: the set is the mask `start` read
            unsafe {
                libc::pthread_sigmask(libc::SIG_SETMASK, &self.0, std::ptr::null_mut());
            }
        }
    }

    /// Waits up to a second for the children other threads are starting to be tracked
    fn await_spawns() {
        for _ in 0..200 {
            if SPAWNING.load(Ordering::SeqCst) == 0 {
                return;
            }
            pause();
        }
    }

    /// Sleeps 5 ms; async-signal-safe
    fn pause() {
        // SAFETY: poll is async-signal-safe, and with no descriptors it only sleeps
        unsafe {
            libc::poll(std::ptr::null_mut(), 0, 5);
        }
    }

    /// Starts no more children and kills every running group
    pub(super) fn end_groups() {
        ENDING.store(true, Ordering::SeqCst);
        await_spawns();
        signal_groups(libc::SIGKILL);
    }

    fn signal_groups(sig: libc::c_int) {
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
                pause();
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
        await_spawns();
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader};
    use std::os::unix::process::ExitStatusExt;
    use std::time::{Duration, Instant};

    /// Tells a copy of this test binary what to do. Each test that ends or stops the process runs
    /// in one
    const ROLE: &str = "WARPSPEC_PROC_TEST_ROLE";

    fn role() -> Option<String> {
        std::env::var(ROLE).ok()
    }

    /// A copy of this binary that runs only `test`, in the part `role`
    fn copy(test: &str, role: &str) -> Command {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        // tests mount this file under other paths too
        let (_, module) = module_path!().split_once("::").unwrap();
        cmd.args(["--exact", &format!("{module}::{test}"), "--nocapture"])
            .env(ROLE, role);
        cmd
    }

    /// Gives the copy the signals' defaults, which a shell may have set to ignored, and no core
    /// dump, then the product's handlers
    fn take_signals() {
        // SAFETY: signal and setrlimit have no memory-safety preconditions
        unsafe {
            for sig in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT] {
                libc::signal(sig, libc::SIG_DFL);
            }
            let none = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            libc::setrlimit(libc::RLIMIT_CORE, &none);
        }
        install_signal_handlers();
    }

    fn sleeper() -> Command {
        let mut cmd = Command::new("sh");
        // no inherited pipe, which would hold a reader of this process's output open
        cmd.args(["-c", "sleep 30 & echo $!; wait"])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        cmd
    }

    /// The pid of the sleep the shell in `group` started
    fn grandchild(group: &mut Group) -> i32 {
        let mut line = String::new();
        BufReader::new(group.take_stdout().unwrap())
            .read_line(&mut line)
            .unwrap();
        line.trim().parse().unwrap()
    }

    /// Whether `pid` runs; a zombie does not, as an init that never reaps may leave one
    fn alive(pid: i32) -> bool {
        if cfg!(target_os = "linux") {
            return std::fs::read_to_string(format!("/proc/{pid}/stat")).is_ok_and(|stat| {
                !stat
                    .rsplit_once(") ")
                    .is_some_and(|(_, rest)| rest.starts_with(['Z', 'X']))
            });
        }
        // SAFETY: kill with signal 0 only checks that the process exists
        unsafe { libc::kill(pid, 0) == 0 }
    }

    fn assert_dies(pid: i32, what: &str) {
        let start = Instant::now();
        while alive(pid) {
            assert!(
                start.elapsed() < Duration::from_secs(5),
                "{what}: {pid} outlived its group"
            );
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    /// Runs the copy, which must die of `sig` after it printed its grandchild, now dead
    fn assert_copy_dies(test: &str, role: &str, sig: libc::c_int) {
        let out = copy(test, role).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.signal(), Some(sig), "{role}: {text}");
        let sleep = text
            .lines()
            .find_map(|l| l.split_once("sleep "))
            .unwrap_or_else(|| panic!("{role}: no sleep pid in {text}"));
        assert_dies(sleep.1.trim().parse().unwrap(), role);
    }

    #[test]
    fn output_matches_command_output() {
        let out =
            output(Command::new("sh").args(["-c", "echo out; echo err >&2; exit 3"])).unwrap();
        assert_eq!(out.stdout, b"out\n");
        assert_eq!(out.stderr, b"err\n");
        assert_eq!(out.status.code(), Some(3));
    }

    #[test]
    fn dropping_a_group_kills_its_grandchildren() {
        let mut group = Group::spawn(&mut sleeper()).unwrap();
        let sleep = grandchild(&mut group);
        // SAFETY: getpgid has no memory-safety preconditions
        assert_eq!(unsafe { libc::getpgid(sleep) }, group.child.id() as i32);
        drop(group);
        assert_dies(sleep, "drop");
    }

    #[test]
    fn a_signal_kills_the_running_groups() {
        if let Some(sig) = role().and_then(|s| s.parse().ok()) {
            take_signals();
            // the sleep is a grandchild, so only the handler's group kill ends it
            let mut group = Group::spawn(&mut sleeper()).unwrap();
            println!("sleep {}", grandchild(&mut group));
            // SAFETY: raise has no memory-safety preconditions
            unsafe { libc::raise(sig) };
            unreachable!("the signal ends the process");
        }
        for sig in [libc::SIGTERM, libc::SIGINT, libc::SIGHUP, libc::SIGQUIT] {
            assert_copy_dies("a_signal_kills_the_running_groups", &sig.to_string(), sig);
        }
    }

    /// A signal that comes while a child is being started, before it is tracked, kills it too,
    /// whichever thread the system picks to take the signal
    #[test]
    fn a_signal_held_before_a_spawn_kills_it() {
        if let Some(role) = role() {
            take_signals();
            let spawning = unix::Spawning::start();
            // SAFETY: raise and kill have no memory-safety preconditions
            unsafe {
                if role == "this thread" {
                    libc::raise(libc::SIGTERM);
                } else {
                    // blocked here, so the harness's main thread takes it
                    libc::kill(libc::getpid(), libc::SIGTERM);
                }
            }
            std::thread::sleep(Duration::from_millis(100));
            let mut group = Group::spawn_held(&mut sleeper(), &spawning).unwrap();
            println!("sleep {}", grandchild(&mut group));
            drop(spawning);
            // the thread that took the signal ends the process
            std::thread::sleep(Duration::from_secs(20));
            unreachable!("the held signal ends the process");
        }
        for role in ["this thread", "another thread"] {
            assert_copy_dies("a_signal_held_before_a_spawn_kills_it", role, libc::SIGTERM);
        }
    }

    /// A read blocked across Ctrl-Z and `fg` finishes instead of failing as interrupted
    #[cfg(target_os = "linux")]
    #[test]
    fn a_stop_resumes_a_blocked_call() {
        use std::io::{Read, Write};

        if role().is_some() {
            install_signal_handlers();
            // SAFETY: gettid has no preconditions
            println!("ready {}", unsafe { libc::gettid() });
            let mut b = [0u8; 1];
            // SAFETY: b is a valid one-byte buffer
            let n = unsafe { libc::read(0, b.as_mut_ptr().cast(), 1) };
            println!("read {n} {}", io::Error::last_os_error());
            return;
        }

        let mut copy = copy("a_stop_resumes_a_blocked_call", "read")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let pid = copy.id() as i32;
        let mut out = BufReader::new(copy.stdout.take().unwrap());
        // the thread that blocks in read; the harness runs it apart from the main one
        let tid: libc::c_long = loop {
            let mut line = String::new();
            assert_ne!(out.read_line(&mut line).unwrap(), 0, "no ready line");
            if let Some((_, t)) = line.split_once("ready ") {
                break t.trim().parse().unwrap();
            }
        };
        let await_state = |task: &str, state: char, want: bool| {
            let start = Instant::now();
            loop {
                let stat = std::fs::read_to_string(format!("/proc/{pid}/{task}stat")).unwrap();
                let (_, rest) = stat.rsplit_once(") ").unwrap();
                if rest.starts_with(state) == want {
                    return;
                }
                assert!(start.elapsed() < Duration::from_secs(5), "{stat}");
                std::thread::sleep(Duration::from_millis(10));
            }
        };
        // asleep in the read
        await_state(&format!("task/{tid}/"), 'S', true);
        std::thread::sleep(Duration::from_millis(100));
        // Ctrl-Z as the kernel may deliver it, to the thread blocked in the system call
        // SAFETY: tgkill and kill have no memory-safety preconditions
        unsafe {
            libc::syscall(
                libc::SYS_tgkill,
                libc::c_long::from(pid),
                tid,
                libc::SIGTSTP,
            )
        };
        await_state("", 'T', true);
        // SAFETY: as above
        unsafe { libc::kill(pid, libc::SIGCONT) };
        await_state("", 'T', false);
        copy.stdin.take().unwrap().write_all(b"x").unwrap();
        let mut rest = String::new();
        out.read_to_string(&mut rest).unwrap();
        assert!(copy.wait().unwrap().success(), "{rest}");
        assert!(rest.lines().any(|l| l.starts_with("read 1 ")), "{rest}");
    }
}
