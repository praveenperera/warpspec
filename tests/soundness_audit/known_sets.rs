//! Sets of more than 4,096 members, which the compiler keeps as their parts or as a constant
//! table and walks by a loop, where it writes code for each member of a smaller one. A walk
//! must still meet the members in TLC's order, run every test and row of a set TLC builds
//! whole before it uses one, raise the first error alone, and count towards `-maxSetSize` what
//! TLC counts: nothing for a range, every row for a map, the kept members for a filter. Sets
//! only a run knows, and functions of a large domain, follow the same rules
//!
//! Each answer is TLC 2026.12.01's (`-workers 1`)

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, assert_answer};
use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, arg, case_tests, check, write_spec};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// What TLC gives for a case, with states as distinct, generated and depth
enum Want {
    Passed(u64, u64, u64),
    /// The invariant fails on this state of Init
    ViolatedInitially([&'static str; 2]),
    /// The invariant fails on this successor of the initial state
    Violated((u64, u64, u64), [&'static str; 2]),
    /// The exit code of an error in Init or, past the initial state, in Next
    Error(i32, (u64, u64, u64)),
    /// The exit code of an error evaluating the invariant on the one initial state, and that
    /// state where TLC shows it
    InvariantError(i32, Option<[&'static str; 2]>),
}

/// A spec of the variables `x` and `y`
struct Case {
    init: &'static str,
    next: &'static str,
    inv: &'static str,
    flags: &'static [&'static str],
    want: Want,
}

fn state([x, y]: [&str; 2]) -> Value {
    json!({"x": x, "y": y})
}

/// The storage modes `backend` checks in, each with room for every state of a case. A cold
/// default check takes its compact modes from the JIT, which the JIT's own runs cover
fn storage(dir: &Path, backend: &str) -> Vec<(&'static str, Vec<String>)> {
    let compact = ["--compact", "4096", "--skip-liveness"].map(String::from);
    let spill = dir.join(format!("spill-{backend}"));
    let spilled = ["--spill", arg(&spill), "--spill-ram", "0"].map(String::from);
    let mut modes = vec![("exact", Vec::new())];
    if backend != AUTO_COLD {
        modes.push(("compact", compact.to_vec()));
        modes.push(("spill", [&compact[..], &spilled].concat()));
    }
    modes
}

/// Asserts both compiled engines and the cold default check give TLC's answer in every
/// storage mode
fn follows_tlc(case: Case) {
    let Case {
        init,
        next,
        inv,
        flags,
        want,
    } = case;
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLES x, y\nInit == {init}\n\
         Next == {next}\nInv == {inv}\n====\n"
    );
    let first = state(["0", "3"]);
    let (one, two);
    let answer = match want {
        Want::Passed(distinct, generated, depth) => Answer::passed((distinct, generated, depth)),
        Want::ViolatedInitially(at) => {
            one = [state(at)];
            Answer::violated_initially("Inv", &one)
        }
        Want::Violated(totals, at) => {
            two = [first, state(at)];
            Answer::violated("Inv", totals, &two)
        }
        Want::Error(exit, totals @ (0, ..)) => Answer::error(exit, "init_evaluation", totals, &[]),
        Want::Error(exit, totals) => {
            one = [first];
            Answer::error(exit, "next_evaluation", totals, &one)
        }
        Want::InvariantError(exit, None) => Answer::invariant_error(exit, "Inv", (1, 1, 1), &[]),
        Want::InvariantError(exit, Some(at)) => {
            one = [state(at)];
            Answer::invariant_error(exit, "Inv", (1, 1, 1), &one)
        }
    };
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", &tla, CFG);
    for backend in BACKENDS {
        for (mode, storage) in storage(dir.path(), backend) {
            let args: Vec<String> = (flags.iter().copied().chain(storage.iter().map(|s| &**s)))
                .map(String::from)
                .collect();
            let (code, v) = check(&spec, &conf, backend, &args);
            assert_answer(&format!("{backend} {mode}"), code, &v, &answer);
        }
    }
}

case_tests! {
    a_large_set, follows_tlc;
    a_failing_map_row => Case {
        init: "y = 3 /\\ x \\in {1 \\div (9000 - k) : k \\in 1..9000}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(75, (0, 0, 0)),
    },
    a_failing_filter_member => Case {
        init: "y = 3 /\\ x \\in {k \\in 1..9000 : 1 \\div (k - 5000) < 5}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(75, (0, 0, 0)),
    },
    many_repeats => Case {
        init: "y = 3 /\\ x \\in {(k * 5) % 7 : k \\in 1..9000}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(7, 14, 1),
    },
    integers_out_of_order => Case {
        init: "y = 3 /\\ x \\in {(k * 7919) % 10007 : k \\in 1..10006}",
        next: "UNCHANGED <<x, y>>",
        inv: "x < 5000",
        flags: &[],
        want: Want::ViolatedInitially(["5000", "3"]),
    },
    pairs_out_of_order => Case {
        init: "y = 3 /\\ x \\in {<<(k * 7919) % 10007, k>> : k \\in 1..10006}",
        next: "UNCHANGED <<x, y>>",
        inv: "x[2] < 9000",
        flags: &[],
        want: Want::ViolatedInitially(["<<10, 9614>>", "3"]),
    },
    records_out_of_order => Case {
        init: "y = 3 /\\ x \\in {[b |-> (k * 7919) % 10007, a |-> k % 50] : k \\in 1..10006}",
        next: "UNCHANGED <<x, y>>",
        inv: "x.b < 9000",
        flags: &[],
        want: Want::ViolatedInitially(["[b |-> 9000, a |-> 2]", "3"]),
    },
    a_later_bound => Case {
        init: "y \\in 1..3 /\\ x \\in 1..5000",
        next: "UNCHANGED <<x, y>>",
        inv: "x < 4990 \\/ y # 2",
        flags: &[],
        want: Want::ViolatedInitially(["4990", "2"]),
    },
    two_bounds => Case {
        init: "\\E a \\in 1..90, b \\in 1..90 : x = a /\\ y = b",
        next: "UNCHANGED <<x, y>>",
        inv: "x + y < 100",
        flags: &[],
        want: Want::ViolatedInitially(["90", "10"]),
    },
    next_failing_map_row => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {1 \\div (9000 - k) : k \\in 1..9000}",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (1, 1, 1)),
    },
    next_failing_filter_member => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {k \\in 1..9000 : 1 \\div (k - 5000) < 5}",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (1, 1, 1)),
    },
    next_exists_failing_member => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ \\E k \\in {j \\in 1..9000 : 1 \\div (j - 5000) < 5} : x' = k",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (1, 1, 1)),
    },
    next_lazy_filter_fails_late => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {p \\in (1..100) \\X (1..90) : IF p[1] < 50 THEN p[2] = 1 ELSE 1 \\div (p[1] - 50) < 5}",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (50, 50, 2)),
    },
    next_violation => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {(k * 7919) % 10007 : k \\in 1..10006}",
        inv: "y = 4 => x < 9000",
        flags: &[],
        want: Want::Violated((9001, 9001, 2), ["9000", "4"]),
    },
    next_range_violation => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in 1..9000",
        inv: "x < 7000",
        flags: &[],
        want: Want::Violated((7001, 7001, 2), ["7000", "4"]),
    },
    next_cap => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in (1..9000) \\cap {k * 1500 : k \\in 1..5000}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(7, 7, 2),
    },
    next_minus => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in (1..9000) \\ {k \\in 1..9000 : k % 1000 # 7}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(10, 10, 2),
    },
    not_reached => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ IF x = 1 THEN x' \\in {1 \\div (k - 8999) : k \\in 1..9000} ELSE x' = 2",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    invariant_member => Case {
        init: "x = 0 /\\ y = 3",
        next: "x < 5 /\\ x' = x + 1 /\\ UNCHANGED y",
        inv: "3 * x \\in {(k * 3) % 30000 : k \\in 1..10000} \\/ x = 4",
        flags: &[],
        want: Want::Passed(6, 6, 6),
    },
    invariant_member_fails => Case {
        init: "x = 0 /\\ y = 3",
        next: "UNCHANGED <<x, y>>",
        inv: "x \\in {1 \\div (k - 8999) : k \\in 1..9000}",
        flags: &[],
        want: Want::InvariantError(75, None),
    },
    invariant_member_of_another_kind => Case {
        init: "x = \"a\" /\\ y = 3",
        next: "UNCHANGED <<x, y>>",
        inv: "x \\in {k * 2 : k \\in 1..5000}",
        flags: &[],
        want: Want::InvariantError(75, Some(["\"a\"", "3"])),
    },
    invariant_quantifier => Case {
        init: "x = 0 /\\ y = 3",
        next: "UNCHANGED <<x, y>>",
        inv: "\\A k \\in {(j * 7919) % 10007 : j \\in 1..10006} : k > x",
        flags: &[],
        want: Want::Passed(1, 2, 1),
    },
    invariant_quantifier_fails => Case {
        init: "x = 0 /\\ y = 3",
        next: "UNCHANGED <<x, y>>",
        inv: "\\A k \\in 1..9000 : 1 \\div (k - 5000) < 5",
        flags: &[],
        want: Want::InvariantError(75, None),
    },
    function_applied => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = [k \\in 1..9000 |-> k * 2][y * 100]",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    function_compared => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = IF [k \\in 1..9000 |-> k * 2] = [k \\in 1..9000 |-> k + k] THEN 1 ELSE 2",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    function_differs => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = IF [k \\in 1..9000 |-> k] = [k \\in 1..9000 |-> k % 9000] THEN 1 ELSE 2",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    function_domain => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = IF 9000 \\in DOMAIN [k \\in 1..9000 |-> k * 2] THEN 1 ELSE 2",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    function_row_fails => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = [k \\in 1..9000 |-> 1 \\div (k - 8999)][8999]",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (1, 1, 1)),
    },
    function_applied_outside => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = [k \\in 1..9000 |-> k * 2][y + 9000]",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(75, (1, 1, 1)),
    },
    run_filter => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {k \\in 1..9000 : k % 1000 = y}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(10, 10, 2),
    },
    run_filter_fails => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {k \\in 1..9000 : 1 \\div (k - 4997 - y) < 5}",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (1, 1, 1)),
    },
    run_exists => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ \\E k \\in {j \\in 1..9000 : j > y} : k % 3000 = 0 /\\ x' = k",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(4, 4, 2),
    },
    run_cardinality => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = Cardinality({k \\in 1..9000 : k > y})",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    run_map_member => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = IF y * 7 \\in {k * y : k \\in 1..5000} THEN 1 ELSE 2",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    run_map_repeats => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {(k + y) % 7 : k \\in 1..9000}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(8, 8, 2),
    },
    run_cap => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {k \\in (1..9000) \\cap {j * y : j \\in 1..5000} : k > 8990}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(5, 5, 2),
    },
    run_factor => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ \\E p \\in {k \\in 1..9000 : k > y} \\X {1, 2} : p[1] % 1000 = 7 /\\ x' = p[1] + p[2]",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(19, 19, 2),
    },
    run_choose => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = CHOOSE k \\in 1..9000 : k > y * 2000",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2, 2, 2),
    },
    choose_none => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = CHOOSE k \\in 1..9000 : k > y * 3000",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(75, (1, 1, 1)),
    },
    choose_fails_first => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = CHOOSE k \\in 1..9000 : 1 \\div (k - 5000) > y",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (1, 1, 1)),
    },
    run_range => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {k \\in y..9000 : k % 2000 = 1}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(5, 5, 2),
    },
    limit_range => Case {
        init: "y = 3 /\\ x \\in 1..5001",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Passed(5001, 10002, 1),
    },
    limit_map_rows => Case {
        init: "y = 3 /\\ x \\in {k % 7 : k \\in 1..5001}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Error(75, (0, 0, 0)),
    },
    limit_map_fits => Case {
        init: "y = 3 /\\ x \\in {k % 7 : k \\in 1..5000}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Passed(7, 14, 1),
    },
    limit_filter_kept => Case {
        init: "y = 3 /\\ x \\in {k \\in 1..9000 : k > 3999}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Error(75, (0, 0, 0)),
    },
    limit_filter_fits => Case {
        init: "y = 3 /\\ x \\in {k \\in 1..9000 : k > 4000}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Passed(5000, 10000, 1),
    },
    limit_run_filter => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = Cardinality({k \\in 1..9000 : k > 3996 + y})",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Error(75, (1, 1, 1)),
    },
    limit_run_filter_fits => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' = Cardinality({k \\in 1..9000 : k > 3997 + y})",
        inv: "TRUE",
        flags: &["--max-set-size", "5000"],
        want: Want::Passed(2, 2, 2),
    },
    invariant_over_functions => Case {
        init: "x = 0 /\\ y = 3",
        next: "x' = (x + 1) % 3 /\\ y' = y",
        inv: "\\E f \\in [1..4 -> 1..9] : f[1] = x + 1",
        flags: &[],
        want: Want::Passed(3, 4, 3),
    },
    a_lazy_member_fails => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {p \\in (1..10) \\X (1..9) : 1 \\div (p[1] - 2 - y) < 5}",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (37, 37, 2)),
    },
    a_large_lazy_member_fails => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {p \\in (1..100) \\X (1..90) : 1 \\div (p[1] - 50 - y) < 5}",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (4681, 4681, 2)),
    },
    a_lazy_member_fails_under_a_difference => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in ({p \\in (1..10) \\X (1..9) : 1 \\div (p[1] - 2 - y) < 5} \\ {<<1, 1>>})",
        inv: "TRUE",
        flags: &[],
        want: Want::Error(255, (36, 36, 2)),
    },
    init_filter_with_a_test_of_much_work => Case {
        init: "y = 3 /\\ x \\in {i \\in 1..5000 : \\A a \\in 1..30 : Cardinality([1..2 -> {a, 7, i}]) > 4 * (i % 2)}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2500, 5000, 1),
    },
    init_filter_over_functions_of_a_member => Case {
        init: "y = 3 /\\ x \\in {i \\in 1..5000 : \\A a \\in 1..30 : Cardinality([1..(i % 3) -> {a, 7}]) > i % 2}",
        next: "UNCHANGED <<x, y>>",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(2500, 5000, 1),
    },
    next_filter_known_only_row_by_row => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {i \\in 1..5000 : 2 ^ (i % 5) > 3}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(3001, 3001, 2),
    },
    next_map_known_only_row_by_row => Case {
        init: "x = 0 /\\ y = 3",
        next: "y = 3 /\\ y' = 4 /\\ x' \\in {IF i ^ 2 > 50 THEN i ELSE 0 : i \\in 1..5000}",
        inv: "TRUE",
        flags: &[],
        want: Want::Passed(4995, 4995, 2),
    },
}
