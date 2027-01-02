//! `\\A` in an action over members known only at run time, with TLC's assignments, counts and
//! errors: the first member assigns, and the others are tested last to second

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};

/// Checks `next` from the three states where `S` is `1..1`, `1..2` or `1..3`, and that every
/// engine and storage gives `exit` with these distinct, generated and depth counts
fn answers(name: &str, next: &str, exit: i64, want: (u64, u64, u64)) {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join(format!("{name}.tla"));
    let body = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets\n\
         VARIABLES x, y, S\nInit == x = 0 /\\ y = 1 /\\ S \\in {{{{1}}, {{1, 2}}, {{1, 2, 3}}}}\n\
         Next == ({next}) /\\ UNCHANGED S\n====\n"
    );
    std::fs::write(&spec, body).unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    let spec = spec.to_str().unwrap();
    let spill = tmp.path().join("spill");
    let spill = ["--compact", "1024", "--spill", spill.to_str().unwrap()];
    for (backend, storage) in [
        ("interp", &[][..]),
        ("jit", &[]),
        ("jit", &["--compact", "1024"]),
        ("jit", &spill),
    ] {
        let args = ["check", spec, "--cpu", "--json", "--threads", "1"];
        let v = json(&run(
            &[&args[..], &["--cpu-backend", backend], storage].concat()
        ));
        let at = format!("{name} on {backend} {storage:?}");
        assert_eq!(v["exit_code"], exit, "{at}: {v}");
        assert_eq!(counts(&v), want, "{at}: {v}");
    }
}

#[test]
fn the_first_member_assigns_and_the_others_test() {
    for (name, next) in [
        ("OverSet", r"\A i \in S : x' = 1 /\ y' = y /\ i <= 3"),
        (
            "OverInterval",
            r"\A i \in 1..Cardinality(S) : x' = 1 /\ y' = y",
        ),
        (
            "OverTwo",
            r"\A i \in S, j \in 1..Cardinality(S) : x' = 1 /\ y' = y /\ i + j > 1",
        ),
        (
            "OverTuples",
            r"\A <<i, j>> \in {<<k, k + 1>> : k \in S} : x' = 1 /\ y' = y /\ j > i",
        ),
        (
            "OverSubsets",
            r"\A i \in SUBSET S : x' = 1 /\ y' = y /\ i \subseteq S",
        ),
        (
            "OverUnion",
            r"\A i \in S \cup {5} : x' = 1 /\ y' = y /\ i < 6",
        ),
        ("Nested", r"\A i \in S : \A j \in 1..i : x' = 1 /\ y' = y"),
        (
            "ReadsPrimed",
            r"y' = y /\ \A i \in S : IF i = 1 THEN x' = 1 ELSE x' >= i - 2",
        ),
        (
            "ReadAfter",
            r"(\A i \in S : x' = 1 /\ i < 9) /\ y' = y + x' - 1",
        ),
    ] {
        answers(name, next, 0, (6, 9, 2));
    }
    answers(
        "SomeFail",
        r"\A i \in S : x' = 1 /\ y' = y /\ i < 3",
        0,
        (5, 7, 2),
    );
}

/// Each path through the first member goes on alone, and a path that two alternatives give
/// counts twice
#[test]
fn every_path_of_a_member_counts() {
    answers(
        "Forks",
        r"\A i \in S : (x' = 1 \/ x' = 2) /\ y' = y",
        0,
        (9, 21, 2),
    );
    answers(
        "Chooses",
        r"\A i \in S : x' \in {1, i, 2} /\ y' = y",
        0,
        (9, 21, 2),
    );
    answers(
        "Repeats",
        r"\A i \in S : (x' = 1 \/ (TRUE /\ x' = 1)) /\ y' = y",
        0,
        (6, 31, 2),
    );
}

/// The walk meets the error of the last member before the second's, and none past a member that
/// fails first
#[test]
fn errors_come_in_the_order_of_the_walk() {
    let third = "(IF i = 3 THEN FALSE ELSE IF i = 2 THEN <<TRUE>>[i] ELSE TRUE)";
    for (name, domain) in [
        ("LastFails", "S"),
        ("LastFailsInterval", "y..Cardinality(S)"),
    ] {
        let next = format!(r"\A i \in {domain} : x' = 1 /\ y' = y /\ {third}");
        answers(name, &next, 75, (4, 4, 2));
    }
    let first = r"\A i \in S : x' = 1 /\ y' = y /\ (IF i = 1 THEN <<TRUE>>[i + 1] ELSE FALSE)";
    answers("FirstErrs", first, 75, (3, 3, 1));
    let none = r"y' = y /\ \A i \in S : IF i = 2 THEN x' = 1 ELSE x' > 0";
    answers("Unassigned", none, 75, (3, 3, 1));
}

/// A variable that only some paths to an equation assigned is tested on those and assigned on
/// the others
#[test]
fn an_equation_assigns_where_no_path_has() {
    for (name, next, want) in [
        (
            "NoMember",
            r"(\A i \in S \ S : x' = 1) /\ x' = 2 /\ y' = y",
            (6, 9, 2),
        ),
        (
            "NoInterval",
            r"(\A i \in 3..x : x' = 1) /\ x' = 2 /\ y' = y",
            (6, 9, 2),
        ),
        (
            "OneArm",
            r"(IF 3 \in S THEN x' = 1 ELSE TRUE) /\ x' = 2 /\ y' = y",
            (5, 7, 2),
        ),
        (
            "Implied",
            r"(3 \in S => x' = 1) /\ x' \in {1, 7} /\ y' = y",
            (8, 17, 2),
        ),
        (
            "OneBranch",
            r"(x' = 1 \/ 2 \notin S) /\ x' = 5 - y /\ y' = y",
            (4, 5, 2),
        ),
        (
            "ReadOnce",
            r"(x' = 1 \/ 2 \notin S) /\ x' = 5 /\ y' = x'",
            (4, 5, 2),
        ),
        (
            "Kept",
            r"(x' = 1 \/ 2 \notin S) /\ y' = y /\ UNCHANGED x",
            (3, 4, 1),
        ),
    ] {
        answers(name, next, 0, want);
    }
}
