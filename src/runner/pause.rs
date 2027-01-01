//! Keeps `warpspec` alive while a checkpointing runner pauses. The runner has a process group
//! of its own, so Ctrl-C and SIGTERM reach it only through this process, which passes them on
//! and waits to print the paused report: the runner pauses at its next level boundary, and a
//! second Ctrl-C stops it at once. On Linux the runner also pauses if this process dies. On
//! Windows the console sends Ctrl-C to both processes, so this one only ignores it

use std::io;
use std::process::{Child, ChildStderr, ChildStdout, Command, ExitStatus};
use std::sync::{Mutex, MutexGuard, PoisonError};

/// A runner that pauses on the signals this process gets. Dropping it kills and reaps one that
/// has not exited, and then puts back the signal handling this process had
pub struct PausableChild {
    child: Child,
    /// Given back once the runner is reaped
    _signals: Held,
}

impl PausableChild {
    /// Starts `cmd`. A signal that comes before the runner has its pid reaches it once it does
    pub fn spawn(cmd: &mut Command) -> io::Result<Self> {
        let signals = Held::take();
        imp::own_group(cmd);
        let child = cmd.spawn()?;
        signals.forward_to(&child);
        Ok(Self {
            child,
            _signals: signals,
        })
    }

    pub fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.child.stdout.take()
    }

    pub fn take_stderr(&mut self) -> Option<ChildStderr> {
        self.child.stderr.take()
    }

    pub fn wait(&mut self) -> io::Result<ExitStatus> {
        self.child.wait()
    }
}

impl Drop for PausableChild {
    fn drop(&mut self) {
        if !matches!(self.child.try_wait(), Ok(Some(_))) {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

/// Ctrl-C and SIGTERM held for one runner, until this drops. Signal handling belongs to the
/// whole process, so a second runner waits for the first to give it up
struct Held {
    replaced: imp::Handlers,
    _only: MutexGuard<'static, ()>,
}

static ONLY: Mutex<()> = Mutex::new(());

impl Held {
    fn take() -> Self {
        let only = ONLY.lock().unwrap_or_else(PoisonError::into_inner);
        Self {
            replaced: imp::install(),
            _only: only,
        }
    }

    /// Passes the signals this process gets on to `child`
    fn forward_to(&self, child: &Child) {
        imp::forward_to(child.id());
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        imp::restore(&self.replaced);
    }
}

/// What the first Ctrl-C prints while the runner pauses, and what a second prints as the
/// runner stops at once
#[cfg(any(unix, windows))]
const PAUSING: &str = "\nwarpspec: pausing at the next level boundary to save a checkpoint; press Ctrl-C again to stop at once\n";
#[cfg(any(unix, windows))]
const STOPPING: &str = "\nwarpspec: stopping; the last checkpoint is kept\n";

/// Whether a Ctrl-C arrived already during this guard
#[cfg(any(unix, windows))]
static SEEN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[cfg(any(unix, windows))]
fn notice() -> &'static str {
    if SEEN.swap(true, std::sync::atomic::Ordering::SeqCst) {
        STOPPING
    } else {
        PAUSING
    }
}

#[cfg(unix)]
mod imp {
    use std::os::unix::process::CommandExt;
    use std::process::Command;
    use std::sync::atomic::{AtomicI32, Ordering};

    static CHILD: AtomicI32 = AtomicI32::new(0);
    /// A signal that came before the runner's pid was known, to pass on once it is
    static PENDING: AtomicI32 = AtomicI32::new(0);

    /// What [`install`] replaced, which [`restore`] puts back
    pub struct Handlers {
        pub int: libc::sigaction,
        pub term: libc::sigaction,
    }

    extern "C" fn on_int(sig: libc::c_int) {
        let msg = super::notice().as_bytes();
        // SAFETY: write is async-signal-safe, and msg outlives the call
        unsafe { libc::write(2, msg.as_ptr().cast(), msg.len()) };
        pass_on(sig);
    }

    extern "C" fn pass_on(sig: libc::c_int) {
        let pid = CHILD.load(Ordering::SeqCst);
        if pid > 0 {
            // SAFETY: kill is async-signal-safe
            unsafe { libc::kill(pid, sig) };
        } else {
            PENDING.store(sig, Ordering::SeqCst);
        }
    }

    fn set_handler(sig: libc::c_int, handler: extern "C" fn(libc::c_int)) -> libc::sigaction {
        // SAFETY: sigaction reads and installs async-signal-safe handlers with SA_RESTART
        unsafe {
            let mut old: libc::sigaction = std::mem::zeroed();
            let mut act: libc::sigaction = std::mem::zeroed();
            act.sa_sigaction = handler as *const () as libc::sighandler_t;
            act.sa_flags = libc::SA_RESTART;
            libc::sigemptyset(&mut act.sa_mask);
            libc::sigaction(sig, &act, &mut old);
            old
        }
    }

    pub fn install() -> Handlers {
        super::SEEN.store(false, Ordering::SeqCst);
        CHILD.store(0, Ordering::SeqCst);
        PENDING.store(0, Ordering::SeqCst);
        Handlers {
            int: set_handler(libc::SIGINT, on_int),
            term: set_handler(libc::SIGTERM, pass_on),
        }
    }

    pub fn forward_to(pid: u32) {
        let pid = i32::try_from(pid).unwrap_or(0);
        CHILD.store(pid, Ordering::SeqCst);
        let sig = PENDING.swap(0, Ordering::SeqCst);
        if sig > 0 && pid > 0 {
            // SAFETY: kill only sends the signal
            unsafe { libc::kill(pid, sig) };
        }
    }

    /// Starts `cmd` in a process group of its own, so that only this process signals it
    pub fn own_group(cmd: &mut Command) {
        // in its own process group the runner hears of a signal only from this process,
        // whether the terminal sent it to the foreground group or a script to this pid alone
        cmd.process_group(0);
        #[cfg(target_os = "linux")]
        let parent = std::process::id();
        // SAFETY: sigemptyset, sigaddset, sigprocmask, prctl, getppid and raise are
        // async-signal-safe, and the closure allocates nothing
        unsafe {
            cmd.pre_exec(move || {
                // block SIGINT and SIGTERM across exec so a signal forwarded before the runner
                // installs its checkpoint pause handlers stays pending instead of killing it
                let mut set: libc::sigset_t = std::mem::zeroed();
                if libc::sigemptyset(&mut set) == -1
                    || libc::sigaddset(&mut set, libc::SIGINT) == -1
                    || libc::sigaddset(&mut set, libc::SIGTERM) == -1
                    || libc::sigprocmask(libc::SIG_BLOCK, &set, std::ptr::null_mut()) == -1
                {
                    return Err(std::io::Error::last_os_error());
                }
                #[cfg(target_os = "linux")]
                {
                    // if this process dies without passing a signal on, the runner pauses
                    // rather than searching unseen
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGTERM) == -1 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if u32::try_from(libc::getppid()).ok() != Some(parent) {
                        libc::raise(libc::SIGTERM);
                    }
                }
                Ok(())
            });
        }
    }

    pub fn restore(Handlers { int, term }: &Handlers) {
        CHILD.store(0, Ordering::SeqCst);
        PENDING.store(0, Ordering::SeqCst);
        for (sig, old) in [(libc::SIGINT, int), (libc::SIGTERM, term)] {
            // SAFETY: `old` is a disposition sigaction gave back
            unsafe { libc::sigaction(sig, old, std::ptr::null_mut()) };
        }
    }
}

#[cfg(windows)]
mod imp {
    use std::sync::atomic::Ordering;
    use windows_sys::Win32::System::Console::{
        CTRL_BREAK_EVENT, CTRL_C_EVENT, SetConsoleCtrlHandler,
    };

    // the console sends Ctrl-C and Ctrl-Break to the runner too
    unsafe extern "system" fn ignore(kind: u32) -> windows_sys::core::BOOL {
        let ours = kind == CTRL_C_EVENT || kind == CTRL_BREAK_EVENT;
        if ours {
            eprint!("{}", super::notice());
        }
        ours.into()
    }

    pub struct Handlers;

    pub fn install() -> Handlers {
        super::SEEN.store(false, Ordering::SeqCst);
        // SAFETY: the handler reads only its argument and writes to stderr
        unsafe { SetConsoleCtrlHandler(Some(ignore), 1) };
        Handlers
    }

    pub fn forward_to(_pid: u32) {}

    pub fn own_group(_cmd: &mut std::process::Command) {}

    pub fn restore(Handlers: &Handlers) {
        // SAFETY: removes the handler `install` added
        unsafe { SetConsoleCtrlHandler(Some(ignore), 0) };
    }
}

#[cfg(not(any(unix, windows)))]
mod imp {
    pub struct Handlers;

    pub fn install() -> Handlers {
        Handlers
    }

    pub fn forward_to(_pid: u32) {}

    pub fn own_group(_cmd: &mut std::process::Command) {}

    pub fn restore(Handlers: &Handlers) {}
}

#[cfg(all(test, unix))]
mod tests {
    use super::{Held, PausableChild, imp::own_group};
    use std::io::{BufRead, BufReader};
    use std::process::{Command, Stdio};
    use std::sync::mpsc;
    use std::time::Duration;

    const READY_LINE: &str = "WARPSPEC_PAUSE_CHILD_READY";

    // single-threaded POSIX probe so SIGTERM delivery lands on the main thread on both Linux and
    // macOS (libtest always runs each test on a spawned worker thread, where XNU's sigpending does
    // not see a process-directed signal parked on the main thread)
    const CHILD_PROBE_C: &str = r#"#define _POSIX_C_SOURCE 200809L
#include <signal.h>
#include <stdio.h>
#include <unistd.h>

static volatile sig_atomic_t caught = 0;

static void on_term(int sig) {
    (void)sig;
    caught += 1;
}

int main(void) {
    struct sigaction old;
    if (sigaction(SIGTERM, NULL, &old) != 0 || old.sa_handler != SIG_DFL) {
        return 10;
    }
    sigset_t mask;
    if (sigprocmask(SIG_SETMASK, NULL, &mask) != 0 || sigismember(&mask, SIGTERM) != 1) {
        return 11;
    }
    puts("WARPSPEC_PAUSE_CHILD_READY");
    fflush(stdout);

    char buf[16];
    while (read(STDIN_FILENO, buf, sizeof(buf)) > 0) {}

    sigset_t pending;
    if (sigpending(&pending) != 0 || sigismember(&pending, SIGTERM) != 1) {
        return 12;
    }
    struct sigaction act = {0};
    act.sa_handler = on_term;
    act.sa_flags = SA_RESTART;
    sigemptyset(&act.sa_mask);
    if (sigaction(SIGTERM, &act, NULL) != 0) {
        return 13;
    }
    sigset_t unblock;
    sigemptyset(&unblock);
    sigaddset(&unblock, SIGTERM);
    if (sigprocmask(SIG_UNBLOCK, &unblock, NULL) != 0) {
        return 14;
    }
    return caught == 1 ? 0 : 15;
}
"#;

    fn handler_of(sig: libc::c_int) -> libc::sighandler_t {
        // SAFETY: a null new action only reads the current one into `old`
        unsafe {
            let mut old: libc::sigaction = std::mem::zeroed();
            assert_eq!(libc::sigaction(sig, std::ptr::null(), &mut old), 0);
            old.sa_sigaction
        }
    }

    #[test]
    fn a_dropped_runner_is_reaped_before_the_handlers_go_back() {
        let only = || [libc::SIGINT, libc::SIGTERM].map(handler_of);
        // another test may hold the signals, which this one waits for
        let before = {
            let held = Held::take();
            [
                held.replaced.int.sa_sigaction,
                held.replaced.term.sa_sigaction,
            ]
        };
        let child = PausableChild::spawn(Command::new("sleep").arg("600")).unwrap();
        let pid = i32::try_from(child.child.id()).unwrap();
        assert!(only().iter().zip(&before).all(|(now, old)| now != old));
        drop(child);
        // SAFETY: signal 0 only asks whether the process exists
        assert_eq!(unsafe { libc::kill(pid, 0) }, -1);

        assert!(PausableChild::spawn(&mut Command::new("/nonexistent/runner")).is_err());
        let held = Held::take();
        assert_eq!(
            [
                held.replaced.int.sa_sigaction,
                held.replaced.term.sa_sigaction
            ],
            before
        );
    }

    #[test]
    fn forwarded_signal_survives_before_handler_install() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("pause_probe.c");
        let bin = dir.path().join("pause_probe");
        std::fs::write(&src, CHILD_PROBE_C).unwrap();
        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
        let compile = Command::new(&cc)
            .arg(&src)
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap_or_else(|e| panic!("failed to invoke C compiler {cc:?}: {e}"));
        assert!(
            compile.status.success(),
            "failed to compile pause probe: {}",
            String::from_utf8_lossy(&compile.stderr)
        );

        let signals = Held::take();
        // raise SIGTERM before spawn so it is saved in PENDING and forwarded by forward_to
        // SAFETY: Held::take() installed the parent SIGTERM handler above
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);

        let mut cmd = Command::new(&bin);
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        own_group(&mut cmd);

        // the steps of PausableChild::spawn, with the child running before it is forwarded to
        let mut child = PausableChild {
            child: cmd.spawn().unwrap(),
            _signals: signals,
        };
        let stdout = child.take_stdout().unwrap();
        let stdin = child.child.stdin.take().unwrap();

        // wait until child has exec'd and confirmed SIG_DFL is still active
        let (tx, rx) = mpsc::channel();
        let reader_thread = std::thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            let mut line = String::new();
            loop {
                line.clear();
                match reader.read_line(&mut line) {
                    Ok(0) => {
                        let _ = tx.send(Err("child exited before signaling readiness"));
                        break;
                    }
                    Ok(_) => {
                        if line.contains(READY_LINE) {
                            let _ = tx.send(Ok(()));
                            break;
                        }
                    }
                    Err(_) => {
                        let _ = tx.send(Err("failed reading child readiness"));
                        break;
                    }
                }
            }
        });
        match rx.recv_timeout(Duration::from_secs(10)) {
            Ok(Ok(())) => {}
            Ok(Err(msg)) => panic!("{msg}"),
            Err(_) => panic!("timed out waiting for pause probe readiness"),
        }

        // forward saved SIGTERM before the child installs any handler, then release stdin
        child._signals.forward_to(&child.child);
        drop(stdin);

        let status = child.wait().unwrap();
        let _ = reader_thread.join();
        assert!(
            status.success(),
            "child did not survive pre-handler SIGTERM delivery: {status:?}"
        );
    }
}
