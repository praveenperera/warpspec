//! Sequences that have one length in every state, which a state holds no length of, beside one
//! whose length varies: one entry, two entries and the whole sequence written, under SYMMETRY
//! and under a VIEW. The counts and the violations are TLC 2026.11.28's

use crate::evaluation_order::{Decline, assert_declined};
use crate::harness::{AUTO_COLD, counts};
use crate::support::{BACKENDS, check, check_all_modes, write_spec};
use serde_json::Value;

const PLACES: &str = r#"---- MODULE Places ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS a, b, c
VARIABLES order, bits, who, steps

vars == <<order, bits, who, steps>>
Procs == {a, b, c}
Perms == Permutations(Procs)
Seen == <<order, bits, who>>

Init ==
  /\ order = <<a, b, c>>
  /\ bits = <<0, 0>>
  /\ who \in Procs
  /\ steps = <<>>

Swap ==
  \E i \in 1..2 :
    /\ order[i] = who
    /\ order' = [order EXCEPT ![i] = order[i + 1], ![i + 1] = order[i]]
    /\ UNCHANGED <<bits, who>>

Flip ==
  \E i \in DOMAIN bits :
    /\ order[i] # who
    /\ bits' = [bits EXCEPT ![i] = 1 - @]
    /\ UNCHANGED <<order, who>>

Turn ==
  /\ bits[1] = bits[2]
  /\ bits' = <<bits[2], 1 - bits[1]>>
  /\ order' = <<order[2], order[3], order[1]>>
  /\ who' = order'[1]

Next == (Swap \/ Flip \/ Turn) /\ steps' = IF Len(steps) < 2 THEN Append(steps, 1) ELSE <<>>

Kept == /\ Len(order) = 3
        /\ {order[i] : i \in 1..3} = Procs
        /\ bits \in [1..2 -> 0..1]
Apart == ~(bits = <<1, 0>> /\ order[3] = who)
====
"#;

const CFG: &str = "CONSTANTS a = a b = b c = c\nINIT Init\nNEXT Next\n";

fn kept(at: &str, code: Option<i32>, v: &Value, want: (u64, u64, u64)) {
    assert_eq!(code, Some(0), "{at}: {v}");
    assert_eq!(counts(v), want, "{at}: {v}");
}

fn apart(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(12), "{at}: {v}");
    assert_eq!(v["violation"]["property"], "Apart", "{at}: {v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{at}: {v}");
}

#[test]
fn a_sequence_of_one_length_is_permuted() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = |inv| format!("{CFG}INVARIANT {inv}\nSYMMETRY Perms\n");
    check_all_modes(dir.path(), "Places", PLACES, &cfg("Kept"), |at, code, v| {
        kept(at, code, v, (36, 93, 7));
    });
    check_all_modes(dir.path(), "Places", PLACES, &cfg("Apart"), apart);
}

/// A compact set keeps no state of a VIEW apart, so it refuses one whatever the spec
#[test]
fn a_sequence_of_one_length_is_projected() {
    let dir = tempfile::tempdir().expect("temp dir");
    for inv in ["Kept", "Apart"] {
        let cfg = format!("{CFG}INVARIANT {inv}\nVIEW Seen\n");
        let (tla, cfg) = write_spec(dir.path(), "Places", PLACES, &cfg);
        for backend in BACKENDS {
            let at = format!("{inv} on {backend}");
            let (code, v) = check(&tla, &cfg, backend, &[]);
            match inv {
                "Kept" => kept(&at, code, &v, (72, 183, 7)),
                _ => apart(&at, code, &v),
            }
            if backend != AUTO_COLD {
                let extra = ["--compact".to_owned(), "16".to_owned()];
                let (code, v) = check(&tla, &cfg, backend, &extra);
                let why = Decline::Generation("--compact under the cfg's VIEW is not supported");
                assert_declined(&at, code, &v, why);
            }
        }
    }
}
