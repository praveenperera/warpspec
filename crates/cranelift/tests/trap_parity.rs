//! Compiled code runs the catalog of `crates/lir/tests/trap_parity.rs`: it traps on an index out
//! of range, a zero divisor and `MIN / -1` of every integer type, and gives Rust's value for
//! every other call. A trap ends the process, so each call that must trap runs in a child of
//! this test binary

use std::process::{Command, ExitStatus};

use warpspec_cranelift::compile_functions;

#[path = "../../lir/tests/support/trap_cases.rs"]
mod trap_cases;

/// The child's side: `name a b`, the call to make
const CALL: &str = "WARPSPEC_CRANELIFT_TRAP_PARITY_CALL";
const THREADS: usize = 4;

/// Ends the process on a trap's signal at once, without the crash reporter a core dump starts
#[cfg(unix)]
fn exit_on_trap() {
    unsafe extern "C" {
        fn signal(sig: i32, handler: extern "C" fn(i32)) -> usize;
        fn _exit(code: i32) -> !;
    }
    extern "C" fn trapped(_: i32) {
        // SAFETY: `_exit` is async-signal-safe
        unsafe { _exit(TRAPPED) }
    }
    const SIGILL: i32 = 4;
    const SIGTRAP: i32 = 5;
    // the runtime's division helper panics where it cannot unwind, which aborts
    const SIGABRT: i32 = 6;
    // x86 division traps in hardware
    const SIGFPE: i32 = 8;
    for sig in [SIGILL, SIGTRAP, SIGABRT, SIGFPE] {
        // SAFETY: the handler only exits
        unsafe { signal(sig, trapped) };
    }
}

/// The child's exit code after a trap
#[cfg(unix)]
const TRAPPED: i32 = 42;

fn trapped(status: ExitStatus) -> bool {
    #[cfg(unix)]
    {
        status.code() == Some(TRAPPED)
    }
    #[cfg(not(unix))]
    {
        // a Windows exception's status
        status.code().is_some_and(|c| c < 0)
    }
}

type Fn2 = extern "C" fn(u64, u64) -> u64;

fn child(call: &str) {
    let mut it = call.split(' ');
    let name = it.next().expect("a name");
    let mut arg = || it.next().expect("an argument").parse().expect("a u64");
    let (a, b) = (arg(), arg());
    let m = warpspec_lir::verify_probe(trap_cases::module()).expect("a well-typed module");
    let jit = compile_functions(&m, &[name]).unwrap_or_else(|e| panic!("{e}"));
    println!("compiled");
    #[cfg(unix)]
    exit_on_trap();
    // SAFETY: every function of the catalog takes two u64s and returns one, and `jit` outlives
    // the call
    let f = unsafe { std::mem::transmute::<*const u8, Fn2>(jit.ptr(name).expect("compiled")) };
    println!("returned {}", f(a, b));
}

#[test]
fn compiled_code_traps_where_rust_does() {
    if let Ok(call) = std::env::var(CALL) {
        return child(&call);
    }
    let m = warpspec_lir::verify_probe(trap_cases::module()).expect("a well-typed module");
    let calls = trap_cases::calls();
    let jit = compile_functions(&m, &trap_cases::names(&calls)).unwrap_or_else(|e| panic!("{e}"));
    let (values, traps): (Vec<_>, Vec<_>) = calls.iter().partition(|c| c.want.is_some());
    for c in values {
        let ptr = jit.ptr(&c.func).expect("compiled");
        // SAFETY: as in `child`
        let f = unsafe { std::mem::transmute::<*const u8, Fn2>(ptr) };
        assert_eq!(Some(f(c.a, c.b)), c.want, "{c:?}");
    }
    assert!(!traps.is_empty());
    std::thread::scope(|s| {
        for part in traps.chunks(traps.len().div_ceil(THREADS)) {
            s.spawn(move || {
                for c in part {
                    let out = Command::new(std::env::current_exe().expect("this test binary"))
                        .args([
                            "--exact",
                            "compiled_code_traps_where_rust_does",
                            "--nocapture",
                        ])
                        .env(CALL, format!("{} {} {}", c.func, c.a, c.b))
                        .output()
                        .expect("run the child");
                    let stdout = String::from_utf8_lossy(&out.stdout);
                    assert!(
                        trapped(out.status)
                            && stdout.contains("compiled")
                            && !stdout.contains("returned"),
                        "{c:?} did not trap: {}: {stdout}{}",
                        out.status,
                        String::from_utf8_lossy(&out.stderr)
                    );
                }
            });
        }
    });
}
