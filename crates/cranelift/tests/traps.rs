//! An index out of its array's range panics in Rust whenever it runs, so the compiled code
//! must compile and then trap exactly where Rust would panic, after the optimizer has folded
//! the index to a literal: on a store nothing reads, and on a read behind a guard or under a
//! value a truth table could find. A trap ends the process, so the test runs each call that
//! must trap in a child process of this test binary

use std::process::{Command, ExitStatus};

use warpspec_cranelift::compile_functions;

const NAMES: [&str; 4] = ["dead_oob", "dead_in_bounds", "guarded_oob", "tabled_oob"];

/// The child's side: `name:x`, the call to make
const CALL: &str = "WARPSPEC_CRANELIFT_TRAP_CALL";

/// Calls `name(x)`, saying on stdout once every function has compiled
fn call(name: &str, x: u64) -> u64 {
    let m = warpspec_gen::fixtures::traps();
    let jit = compile_functions(&m, &NAMES).unwrap_or_else(|e| panic!("{e}"));
    println!("compiled");
    let ptr = jit.ptr(name).expect("compiled");
    // SAFETY: the function takes one u64 and returns one, the signature it was compiled with,
    // and `jit` outlives the call
    let f = unsafe { std::mem::transmute::<*const u8, extern "C" fn(u64) -> u64>(ptr) };
    f(x)
}

/// Whether the child died of a trap rather than exiting, a panic's exit included
fn trapped(status: ExitStatus) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal().is_some()
    }
    #[cfg(not(unix))]
    {
        // a Windows exception's status, such as 0xC000001D for an illegal instruction
        status.code().is_some_and(|c| c < 0)
    }
}

#[test]
fn literal_indices_out_of_range_trap_where_reached() {
    if let Ok(arg) = std::env::var(CALL) {
        let (name, x) = arg.split_once(':').expect("name:x");
        println!("returned {}", call(name, x.parse().expect("an argument")));
        return;
    }
    // each call with what it returns, or `None` for a trap
    let calls = [
        ("dead_in_bounds:4", Some(7)),
        ("guarded_oob:0", Some(0)),
        ("dead_oob:4", None),
        ("guarded_oob:4", None),
        ("tabled_oob:0", None),
    ];
    for (arg, want) in calls {
        let out = Command::new(std::env::current_exe().expect("this test binary"))
            .args([
                "--exact",
                "literal_indices_out_of_range_trap_where_reached",
                "--nocapture",
            ])
            .env(CALL, arg)
            .output()
            .expect("run the child");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let ok = match want {
            Some(v) => out.status.success() && stdout.contains(&format!("returned {v}\n")),
            None => {
                trapped(out.status) && stdout.contains("compiled") && !stdout.contains("returned")
            }
        };
        assert!(
            ok,
            "{arg}: {:?}: {stdout}{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
