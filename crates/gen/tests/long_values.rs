//! What the code for a long value costs, and that it still sees every part. A layout repeats
//! one element form, so the room a value has adds no code to checking it, and the words of a
//! variable that stays as it was are compared in a loop

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End, on_checker_stack};
use warpspec_cranelift::{CompiledModel, bfs};
use warpspec_lir::opt::node_counts;

/// The nodes of a model whose search finds `counts`, distinct, generated and depth
fn nodes(case: &Case, counts: (usize, usize, usize)) -> usize {
    let pkg = case.compile_under(&warpspec_gen::pipeline::control::Unbounded);
    let pkg = pkg.unwrap();
    let lir = pkg.lir().unwrap();
    let found = bfs::search(&CompiledModel::compile(lir).unwrap());
    assert_eq!(found.stop, None);
    let found = (found.distinct, found.generated, found.depth);
    assert_eq!(found.0 as usize, counts.0);
    assert_eq!((found.1 as usize, found.2 as usize), (counts.1, counts.2));
    let (exprs, stmts) = node_counts(lir.module());
    exprs + stmts
}

/// A queue with room for `room` copies of `message`, which may read `n` and `k`
fn queue(room: usize, message: &str) -> Case {
    Case::new(
        "Queue",
        &format!(
            r#"EXTENDS Naturals, Sequences
VARIABLES q, n
Init == q = <<>> /\ n = 0
Put(k) == n < 6 /\ Len(q) < {room} /\ n' = n + k /\ q' = Append(q, {message})
Get == Len(q) > 1 /\ n' = n /\ q' = Tail(q)
Next == Put(1) \/ Put(2) \/ Put(3) \/ Get
Inv == Len(q) <= {room}"#
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
}

#[test]
fn room_for_messages_of_one_value_adds_no_code() {
    on_checker_stack(|| {
        let message = r#"[from |-> 1, to |-> 2, kind |-> "ack", body |-> 7]"#;
        let [few, many] = [20, 200].map(|room| nodes(&queue(room, message), (34, 74, 7)));
        assert!(many < few + 180, "{few} and {many} nodes");
    });
}

/// A slot of several values has bits of its own, which are written one by one
#[test]
fn a_message_of_several_values_is_written_and_cleared() {
    on_checker_stack(|| {
        let message = "[a |-> n = 1, b |-> n = 2, c |-> n = 3, d |-> n > 1, e |-> n > 2]";
        let [few, many] = [20, 60].map(|room| nodes(&queue(room, message), (149, 292, 8)));
        assert!(many < few + 40 * 230, "{few} and {many} nodes");
        queue(20, message).compiles(End::Pass, (149, 292, 8));
    });
}

/// The one element past its width stops the check wherever it is
#[test]
fn every_position_is_checked_to_fit() {
    on_checker_stack(|| {
        for at in [1, 8, 9, 12] {
            let model = Case::new(
                "Fits",
                &format!(
                    r"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = [i \in 1..12 |-> 0]
Next == q' = [i \in 1..12 |-> IF i = {at} THEN q[i] * 2 + 1 ELSE q[i]]"
                ),
                "INIT Init\nNEXT Next\n",
            )
            .int_bits(4)
            .compile_only()
            .expect("a compiled model");
            // 0, 1, 3, 7 and 15 fit, and 31 does not
            assert_eq!(model.failures(), (5, 0, 1), "position {at}");
            model.engines_agree();
        }
    });
}

/// Two functions of `keys` large numbers, of which each step changes one entry or all
fn words(keys: usize, idle: &str) -> Case {
    Case::new(
        "Words",
        &format!(
            r"EXTENDS Naturals
VARIABLES f, g, n
vars == <<f, g, n>>
Zero == [i \in 1..{keys} |-> 0]
Init == f = Zero /\ g = Zero /\ n = 0
Set(i) == n < 2 /\ f[i] = 0 /\ f' = [f EXCEPT ![i] = 1000000000 + i] /\ n' = n + 1 /\ UNCHANGED g
Move == n = 2 /\ n' = 3 /\ g' = f /\ f' = Zero
Idle == n = 3 /\ n' = 4 /\ UNCHANGED <<f, g>>
Next == (\E i \in 1..{keys} : Set(i)) \/ Move{idle}
Spec == Init /\ [][Next]_vars
Seen == [][f' # f]_vars
One == [][UNCHANGED g \/ n' = 3]_vars"
        ),
        "SPECIFICATION Spec\nPROPERTIES Seen One\nCHECK_DEADLOCK FALSE\n",
    )
}

#[test]
fn a_change_in_any_word_is_seen() {
    on_checker_stack(|| {
        words(12, "").compiles(End::Pass, (145, 211, 4));
        words(12, r" \/ Idle").compiles(End::PropertyViolated("Seen".into()), (146, 212, 5));
    });
}

/// `atoms` action properties that each test whether 64 large numbers stay as they are
fn kept(atoms: usize) -> Case {
    let names: Vec<String> = (1..=atoms).map(|k| format!("Kept{k}")).collect();
    let properties: Vec<String> = (1..=atoms)
        .map(|k| format!("Kept{k} == [][n = {k} => UNCHANGED still]_vars"))
        .collect();
    Case::new(
        "Kept",
        &format!(
            r"EXTENDS Naturals
VARIABLES still, n
vars == <<still, n>>
Init == n = 0 /\ \E v \in 0..1 : still = [i \in 1..64 |-> v * 1000000000]
Next == n < 20 /\ n' = n + 1 /\ UNCHANGED still
Spec == Init /\ [][Next]_vars
{}",
            properties.join("\n")
        ),
        &format!(
            "SPECIFICATION Spec\nPROPERTIES {}\nCHECK_DEADLOCK FALSE\n",
            names.join(" ")
        ),
    )
}

#[test]
fn comparing_a_long_variable_takes_one_loop() {
    on_checker_stack(|| {
        let [few, many] = [4, 16].map(|atoms| nodes(&kept(atoms), (42, 42, 21)));
        assert!(many < few + 12 * 200, "{few} and {many} nodes");
    });
}
