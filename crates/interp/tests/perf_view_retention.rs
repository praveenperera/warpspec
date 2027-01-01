//! The memory a VIEW search holds. Resident memory is read for the whole process, so the one
//! test here has its binary to itself

use std::fs;

use warpspec_interp::Limits;

#[path = "support/retention.rs"]
mod retention;
use retention::{assert_passed, run_spec};

/// The most resident memory the process has held, where the system reports it
fn peak_resident_kib() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let peak = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
    peak.trim().strip_suffix(" kB")?.parse().ok()
}

/// Every state writes its set of 512 members out again, in the state and in its VIEW. A copy
/// a state takes 100 MB on one thread and 40 MB on two
#[test]
fn a_view_search_holds_each_set_its_states_repeat_once() {
    let members = |x: &str| {
        let members: Vec<String> = (0..512).rev().map(|i| format!("({x} % 2) + {i}")).collect();
        members.join(", ")
    };
    let spec = format!(
        r"EXTENDS Integers
VARIABLES x, s
Init == x \in 0..3999 /\ s = {{{}}}
Next == x < 8000 /\ x' = x + 4000 /\ s' = {{{}}}
View == <<x, s>>
Inv == (x % 2) + 7 \in s",
        members("x"),
        members("x'")
    );
    for workers in [1, 2] {
        let before = peak_resident_kib();
        let report = run_spec(
            &spec,
            "VIEW View\nCHECK_DEADLOCK FALSE\n",
            workers,
            Limits::default(),
        );
        assert_passed(&report, (12000, 12000, 3));
        if let (Some(before), Some(after)) = (before, peak_resident_kib()) {
            let grew = after - before;
            assert!(grew < 24 << 10, "{workers} workers grew {grew} KiB");
        }
    }
}
