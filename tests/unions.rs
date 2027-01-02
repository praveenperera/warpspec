//! Unions of many sets, and of record sets whose records have different fields: membership in
//! them and states that hold their members, with TLC's counts and errors

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};

/// Checks the invariant `inv` over four states, where `x` counts from 0 and `r` holds records
/// of four shapes, on every engine and storage
fn answers(name: &str, inv: &str, exit: i64, want: (u64, u64, u64)) {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join(format!("{name}.tla"));
    let body = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, r\n\
         Init == x = 0 /\\ r = [a |-> 0]\n\
         Next == x < 3 /\\ x' = x + 1 /\\ r' = IF x = 0 THEN [b |-> x]\n\
         \x20 ELSE IF x = 1 THEN [a |-> x, c |-> 5] ELSE [b |-> x, d |-> {{x}}]\n\
         Inv == {inv}\n====\n"
    );
    std::fs::write(&spec, body).unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    let spec = spec.to_str().unwrap();
    for (backend, storage) in [
        ("interp", &[][..]),
        ("jit", &[]),
        ("jit", &["--compact", "1024"]),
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

/// Forty sets, none of which holds a value of the states, united with `more` at the end
fn forty(set: impl Fn(u32) -> String, more: &[&str]) -> String {
    let sets: Vec<String> = (10..50).map(set).collect();
    let more = more.iter().map(|s| (*s).to_owned());
    sets.into_iter()
        .chain(more)
        .collect::<Vec<_>>()
        .join(r" \cup ")
}

#[test]
fn a_union_of_many_sets_answers() {
    let single = |i| format!("{{{i}}}");
    for (name, inv) in [
        (
            "InfiniteLast",
            format!(r"x \in {}", forty(single, &["Nat"])),
        ),
        (
            "InfiniteFirst",
            format!(r"x \in Nat \cup {}", forty(single, &[])),
        ),
        (
            "InsideAnother",
            format!(r"x \in (1..2) \cup ({})", forty(single, &["Nat"])),
        ),
        ("AllListed", format!(r"x \notin {}", forty(single, &[]))),
    ] {
        answers(name, &inv, 0, (4, 4, 4));
    }
}

#[test]
fn a_union_of_many_record_sets_tests_the_shape() {
    let other = |i| format!("[a : Nat, z{i} : Nat]");
    let all = [
        "[a : Nat]",
        "[b : Nat]",
        "[a : Nat, c : {5}]",
        "[b : Nat, d : SUBSET Nat]",
    ];
    let inv = format!(r"r \in {}", forty(other, &all));
    answers("EveryShape", &inv, 0, (4, 4, 4));
    // the third state's `c` is 5
    let inv = format!(
        r"r \in {}",
        forty(other, &["[a : Nat]", "[b : Nat]", "[a : Nat, c : {1}]"])
    );
    answers("OneFieldOutside", &inv, 12, (3, 3, 3));
    // TLC tests the second state's `b`, a number, against STRING before it reaches `[b : Nat]`
    let inv = format!(
        r"r \in {}",
        forty(other, &["[b : STRING]", "[a : Nat]", "[b : Nat]"])
    );
    answers("FieldOfAnotherKind", &inv, 76, (2, 2, 2));
}

/// Records of four shapes with values of one shape that differ only in an optional field
#[test]
fn a_listed_record_keeps_its_fields_and_shape() {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join("Shapes.tla");
    let body = r#"---- MODULE Shapes ----
EXTENDS Integers, TLC
CONSTANTS a, b
Procs == {a, b}
Msg == [who : Procs, n : 0..1] \cup [who : Procs, n : 0..1, f : {{}, {1}}]
  \cup [who : Procs, n : 0..1, g : {"s", "t"}]
  \cup [who : Procs, n : 0..1, f : {{}, {1}}, g : {"s", "t"}]
VARIABLES m, k
Init == m = [who |-> a, n |-> 0] /\ k = 0
Next == k < 2 /\ k' = k + 1 /\ \E q \in Msg : q # m /\ m' = q
TypeOK == m \in Msg
Inv == ~(k = 2 /\ "f" \in DOMAIN m /\ m.f = {1} /\ m.n = 1)
Perms == Permutations(Procs)
====
"#;
    std::fs::write(&spec, body).unwrap();
    let spec = spec.to_str().unwrap();
    for (symmetry, inv, exit, want) in [
        ("", "TypeOK", 0, (72, 1261, 3)),
        ("SYMMETRY Perms\n", "TypeOK", 0, (37, 666, 3)),
        ("", "Inv", 12, (43, 43, 3)),
    ] {
        let cfg = tmp.path().join("Shapes.cfg");
        let text = format!(
            "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT {inv}\n\
             CHECK_DEADLOCK FALSE\n{symmetry}"
        );
        std::fs::write(cfg, text).unwrap();
        for backend in ["interp", "jit"] {
            let args = ["check", spec, "--cpu", "--json", "--threads", "1"];
            let v = json(&run(&[&args[..], &["--cpu-backend", backend]].concat()));
            let at = format!("{inv} {symmetry:?} on {backend}");
            assert_eq!(v["exit_code"], exit, "{at}: {v}");
            assert_eq!(counts(&v), want, "{at}: {v}");
        }
    }
}
