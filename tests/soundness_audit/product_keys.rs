//! Functions of every pair of two lists, applied to keys a run tells: pairs inside the domain,
//! pairs outside it in either part, and sequences of another length. The counts and the
//! violations are TLC 2026.11.28's

use crate::harness::counts;
use crate::support::check_all_modes;

/// Pairs of a model value and a number, which has gaps between the rows
const PAIRS: &str = r#"---- MODULE Pairs ----
EXTENDS Naturals
CONSTANTS a, b, c
VARIABLES grid, row, col, hit

Rows == {2, 5}
Cells == Rows \X {a, b, c}
After(x) == CASE x = a -> b [] x = b -> c [] x = c -> a

Init ==
  /\ grid = [p \in Cells |-> IF p[2] = b THEN p[1] ELSE 0]
  /\ row = 1
  /\ col \in {a, b}
  /\ hit = 0

Next ==
  LET p == <<row, col>> IN
  /\ row' = (row % 6) + 1
  /\ col' = IF row = 6 THEN After(col) ELSE col
  /\ hit' = IF p \in Cells THEN grid[p] ELSE 9
  /\ grid' = IF p \in Cells /\ grid[p] < 6 THEN [grid EXCEPT ![p] = @ + 3] ELSE grid

Kept == /\ grid[<<5, b>>] \in {5, 8}
        /\ \A r \in Rows : grid[<<r, a>>] + grid[<<r, c>>] <= 12
Apart == ~(grid[<<5, c>>] = 3 /\ grid[<<2, c>>] = 3 /\ grid[<<2, b>>] = 5 /\ hit = 9 /\ row = 1)
====
"#;

/// Sequences of up to three numbers, those of two being keys
const PATHS: &str = r#"---- MODULE Paths ----
EXTENDS Naturals, Sequences
VARIABLES f, path, hit
Keys == (1..2) \X {2, 4}
Init == f = [k \in Keys |-> 0] /\ path = <<>> /\ hit = 0
Extend == /\ Len(path) < 3
          /\ \E x \in 1..2 : path' = Append(path, x)
          /\ UNCHANGED <<f, hit>>
Look == /\ path # <<>>
        /\ hit' = IF path \in Keys THEN f[path] + 1 ELSE 0
        /\ f' = IF path \in Keys THEN [f EXCEPT ![path] = 1] ELSE f
        /\ path' = Tail(path)
Next == Extend \/ Look
Found == hit > 0 => \E k \in Keys : f[k] = 1
Once == hit < 2
====
"#;

const PAIRS_CFG: &str = "CONSTANTS a = a b = b c = c\nINIT Init\nNEXT Next\n";
const PATHS_CFG: &str = "INIT Init\nNEXT Next\n";

/// The invariant `holds` holds over these counts, and `broken` fails in a trace of `len` states
fn answers(
    name: &str,
    tla: &str,
    cfg: &str,
    holds: (&str, (u64, u64, u64)),
    broken: (&str, usize),
) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (invariant, want) = holds;
    check_all_modes(
        dir.path(),
        name,
        tla,
        &format!("{cfg}INVARIANT {invariant}\n"),
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(v), want, "{at}: {v}");
        },
    );
    let (invariant, len) = broken;
    check_all_modes(
        dir.path(),
        name,
        tla,
        &format!("{cfg}INVARIANT {invariant}\n"),
        |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], *invariant, "{at}: {v}");
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(len), "{at}: {v}");
        },
    );
}

#[test]
fn a_pair_is_found_among_pairs() {
    answers(
        "Pairs",
        PAIRS,
        PAIRS_CFG,
        ("Kept", (90, 92, 48)),
        ("Apart", 13),
    );
}

#[test]
fn a_sequence_is_found_among_pairs() {
    answers(
        "Paths",
        PATHS,
        PATHS_CFG,
        ("Found", (102, 191, 10)),
        ("Once", 6),
    );
}
