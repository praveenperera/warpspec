//! What the code for a long value costs, and that it still sees every part. A layout repeats
//! one element form, so the room a value has adds no code to checking it, and the words of a
//! variable that stays as it was are compared in a loop

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End, on_checker_stack};
use warpspec_cranelift::{CompiledModel, LiveModel, bfs};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::Int;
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
        // registers of 64 elements and more are zeroed and copied by other code than shorter ones
        for rooms in [[20, 63], [64, 800]] {
            let [few, many] = rooms.map(|room| nodes(&queue(room, message), (34, 74, 7)));
            assert_eq!(few, many, "{rooms:?}");
        }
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

/// The function that stores a sequence finds the one number past its width wherever it is, and
/// leaves what lies past the length alone
#[test]
fn every_position_is_checked_to_fit() {
    on_checker_stack(|| {
        let case = Case::new(
            "Fits",
            r"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<[a |-> 0, b |-> 0]>>
Next == Len(q) < 12 /\ q' = Append(q, [a |-> q[1].b + 1, b |-> q[Len(q)].b * 2 + 1])",
            "INIT Init\nNEXT Next\n",
        )
        // two to an element are too wide for a packed register
        .int_bits(31);
        let pkg = case.compile_under(&warpspec_gen::pipeline::control::Unbounded);
        let pkg = pkg.unwrap();
        let module = pkg.lir().unwrap().module();
        let lir = Interp::new(module).unwrap();
        let stored = |len: u64, past: Option<usize>| {
            let elems = (0..13).map(|i| {
                let a = if Some(i) == past { 1 << 40 } else { 1 };
                Value::Tuple(vec![Value::int(Int::I64, a), Value::int(Int::I64, 1)])
            });
            let seq = Value::Tuple(vec![
                Value::int(Int::U64, len.into()),
                Value::Array(elems.collect()),
            ]);
            let state = vec![Value::int(Int::U64, 0); module.meta.words as usize];
            let args = &mut [Value::Array(state), seq];
            lir.call("store_part_0", args, None).unwrap().bits() == Some(1)
        };
        assert!(stored(12, None) && !stored(13, None));
        for at in 0..12 {
            assert!(!stored(12, Some(at)), "position {at}");
            assert!(stored(at as u64, Some(at)), "past the length {at}");
        }
    });
}

/// `atoms` action properties that each test whether 64 large numbers stay as they are
fn kept(atoms: usize) -> Case {
    let names: Vec<String> = (1..=atoms).map(|k| format!("Kept{k}")).collect();
    let properties: Vec<String> = (1..=atoms)
        .map(|k| format!("Kept{k} == [][n = {k} - 1 => UNCHANGED still]_vars"))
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

/// The two initial states differ in every word of `still`, and a step that takes any one of
/// them from the other state does not keep it
#[test]
fn a_change_in_any_word_is_seen() {
    on_checker_stack(|| {
        let pkg = kept(1).compile_under(&warpspec_gen::pipeline::control::Unbounded);
        let pkg = pkg.unwrap();
        let lir = pkg.lir().unwrap();
        let live = LiveModel::compile(lir).unwrap().expect("liveness atoms");
        let words = lir.module().meta.words as usize;
        let [s, other] = [0, 1].map(|i| &lir.module().meta.init[i * words..][..words]);
        let atoms = |s: &[u64], t: &[u64]| {
            let mut bits = vec![0; live.step_words()];
            assert_eq!(live.live_step(s, t, true, &mut bits), 0);
            bits
        };
        let kept = atoms(s, s);
        let differ: Vec<usize> = (0..words).filter(|&w| s[w] != other[w]).collect();
        assert!(differ.len() >= 32, "{differ:?}");
        for w in differ {
            let mut t = s.to_vec();
            t[w] = other[w];
            assert_ne!(atoms(s, &t), kept, "word {w}");
        }
    });
}
