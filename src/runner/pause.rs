//! Keeps `warpspec` alive while a checkpointing runner pauses. The runner has a process group
//! of its own, so Ctrl-C and SIGTERM reach it only through this process, which passes them on
//! and waits to print the paused report: the runner pauses at its next level boundary, and a
//! second Ctrl-C stops it at once. On Linux the runner also pauses if this process dies. On
//! Windows the console sends Ctrl-C to both processes, so this one only ignores it

/// Restores the previous signal handling when the runner has exited
pub struct Guard(());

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
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicI32, Ordering};

    static CHILD: AtomicI32 = AtomicI32::new(0);
    /// A signal that came before the runner's pid was known, to pass on once it is
    static PENDING: AtomicI32 = AtomicI32::new(0);
    /// The SIGINT and SIGTERM handlers `install` replaced, which `restore` puts back
    static SAVED: Mutex<Option<[libc::sigaction; 2]>> = Mutex::new(None);
    const HELD: [libc::c_int; 2] = [libc::SIGINT, libc::SIGTERM];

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

    pub fn install() {
        super::SEEN.store(false, Ordering::SeqCst);
        CHILD.store(0, Ordering::SeqCst);
        PENDING.store(0, Ordering::SeqCst);
        let saved = [
            set_handler(libc::SIGINT, on_int),
            set_handler(libc::SIGTERM, pass_on),
        ];
        *SAVED.lock().unwrap_or_else(|e| e.into_inner()) = Some(saved);
    }

    pub fn child(pid: u32) {
        let pid = i32::try_from(pid).unwrap_or(0);
        CHILD.store(pid, Ordering::SeqCst);
        let sig = PENDING.swap(0, Ordering::SeqCst);
        if sig > 0 && pid > 0 {
            // SAFETY: kill only sends the signal
            unsafe { libc::kill(pid, sig) };
        }
    }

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

    pub fn restore() {
        CHILD.store(0, Ordering::SeqCst);
        PENDING.store(0, Ordering::SeqCst);
        let Some(saved) = SAVED.lock().unwrap_or_else(|e| e.into_inner()).take() else {
            return;
        };
        for (sig, old) in HELD.iter().zip(&saved) {
            // SAFETY: `old` is a disposition sigaction gave back
            unsafe { libc::sigaction(*sig, old, std::ptr::null_mut()) };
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

    pub fn install() {
        super::SEEN.store(false, Ordering::SeqCst);
        // SAFETY: the handler reads only its argument and writes to stderr
        unsafe { SetConsoleCtrlHandler(Some(ignore), 1) };
    }

    pub fn child(_pid: u32) {}

    pub fn own_group(_cmd: &mut std::process::Command) {}

    pub fn restore() {
        // SAFETY: removes the handler `install` added
        unsafe { SetConsoleCtrlHandler(Some(ignore), 0) };
    }
}

#[cfg(not(any(unix, windows)))]
mod imp {
    pub fn install() {}

    pub fn child(_pid: u32) {}

    pub fn own_group(_cmd: &mut std::process::Command) {}

    pub fn restore() {}
}

/// Holds Ctrl-C and SIGTERM for a runner about to start, until the guard drops
pub fn hold() -> Guard {
    imp::install();
    Guard(())
}

impl Guard {
    /// Passes the signals this process gets on to the runner `pid`
    pub fn forward_to(&self, pid: u32) {
        imp::child(pid);
    }
}

/// Starts the runner `cmd` in a process group of its own, so that only this process signals it
pub fn own_group(cmd: &mut std::process::Command) {
    imp::own_group(cmd);
}

impl Drop for Guard {
    fn drop(&mut self) {
        imp::restore();
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::{hold, own_group};
    use std::io::{BufRead, BufReader};
    use std::process::{Child, Command, Stdio};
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

    struct ReapChild(Option<Child>);

    impl ReapChild {
        fn new(child: Child) -> Self {
            Self(Some(child))
        }

        fn as_mut(&mut self) -> &mut Child {
            self.0.as_mut().expect("child still owned")
        }

        fn wait(mut self) -> std::process::ExitStatus {
            self.0.take().expect("child still owned").wait().unwrap()
        }
    }

    impl Drop for ReapChild {
        fn drop(&mut self) {
            if let Some(mut child) = self.0.take() {
                let _ = child.kill();
                let _ = child.wait();
            }
        }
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

        let guard = hold();
        // raise SIGTERM before spawn so it is saved in PENDING and forwarded by forward_to
        // SAFETY: hold() installed the parent SIGTERM handler above
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);

        let mut cmd = Command::new(&bin);
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        own_group(&mut cmd);

        let mut child = ReapChild::new(cmd.spawn().unwrap());
        let child_pid = child.as_mut().id();
        let stdout = child.as_mut().stdout.take().unwrap();
        let stdin = child.as_mut().stdin.take().unwrap();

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
        guard.forward_to(child_pid);
        drop(stdin);

        let status = child.wait();
        let _ = reader_thread.join();
        assert!(
            status.success(),
            "child did not survive pre-handler SIGTERM delivery: {status:?}"
        );
    }
}
