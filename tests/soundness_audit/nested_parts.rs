//! Nested entries such as `net[p][q]` read and replaced where the state packs them. Each spec
//! keeps a second copy of its value that every step builds whole, and compares the two. The
//! counts and the violation are TLC 2026.11.28's

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, check_all_modes, write_spec};

/// Sends, replaces an entry twice in one step, swaps entries and rows, writes an entry its own
/// value and replaces a field of a record and an element of an empty sequence
const NESTED: &str = r#"---- MODULE Nested ----
EXTENDS Integers, Sequences, TLC
CONSTANTS P, Turns
VARIABLES net, copy, row, turn
vars == <<net, copy, row, turn>>
M(k, c) == [kind |-> k, clock |-> c]
Put(f, p, q, v) == [i \in P |-> [j \in P |-> IF i = p /\ j = q THEN v ELSE f[i][j]]]
Box == [b : {<<>>, <<1>>, <<1, 2>>}, n : 0..2]
Init == /\ net = [p \in P |-> [q \in P |-> IF p = q THEN <<>> ELSE <<M("req", 0)>>]]
        /\ copy = net
        /\ row = [p \in P |-> [b |-> <<>>, n |-> 0]]
        /\ turn = 0
Send(p, q) == /\ net[p][q] = <<>>
              /\ net' = [net EXCEPT ![p][q] = Append(@, M("req", turn))]
              /\ copy' = Put(copy, p, q, <<M("req", turn)>>)
              /\ row' = [row EXCEPT ![p].b = Append(<<>>, 1), ![q].n = 1]
Reply(p, q) == /\ Len(net[p][q]) = 1
               /\ Head(net[p][q]).kind = "req"
               /\ net' = [net EXCEPT ![p][q] = <<>>, ![q][p] = <<M("ack", 1), M("rel", 2)>>, ![p][q] = Tail(net[p][q])]
               /\ copy' = Put(Put(copy, p, q, <<>>), q, p, IF p = q THEN <<>> ELSE <<M("ack", 1), M("rel", 2)>>)
               /\ row' = [row EXCEPT ![p] = [@ EXCEPT !.n = 2], ![q].b = <<1, 2>>]
Swap(p, q) == /\ p # q
              /\ net[p][q] # net[q][p]
              /\ net' = [net EXCEPT ![p][q] = net[q][p], ![q][p] = net[p][q], ![p][p] = net[p][p]]
              /\ copy' = Put(Put(copy, p, q, copy[q][p]), q, p, copy[p][q])
              /\ row' = [row EXCEPT ![p] = row[q]]
Keep(p) == /\ net' = [net EXCEPT ![p] = @]
           /\ copy' = copy
           /\ row' = [row EXCEPT ![p].b[1] = 1]
Step == \E p, q \in P : Send(p, q) \/ Reply(p, q) \/ Swap(p, q) \/ Keep(p)
Next == turn < Turns /\ turn' = turn + 1 /\ Step
Same == /\ net = copy
        /\ \A p, q \in P : /\ net[p][q] = copy[p][q]
                           /\ (net[p][q] # <<>>) <=> (Len(copy[p][q]) > 0)
                           /\ net[p][q] = <<M("ack", 1), M("rel", 2)>> <=> Len(copy[p][q]) = 2
Typed == \A p \in P : row[p] \in Box
Moved == [][\A p, q \in P : net'[p][q] = copy'[p][q] /\ (net'[p] = net[p] <=> copy'[p] = copy[p])]_vars
Short == \A p, q \in P : p = q \/ net[p][q] # <<M("ack", 1), M("rel", 2)>> \/ turn < 2
Sym == Permutations(P)
====
"#;

/// Replaces fields of a key the function may not have and elements past the end of a sequence
const GONE: &str = r#"---- MODULE Gone ----
EXTENDS Integers, Sequences, TLC
VARIABLES f, g, q, n
Init == /\ f = (1 :> [a |-> <<>>, k |-> 0])
        /\ g = (1 :> [a |-> <<>>, k |-> 0])
        /\ q = <<<<1, 1>>>>
        /\ n = 0
Row(h, i, r) == [j \in DOMAIN h |-> IF j = i THEN r ELSE h[j]]
Grow == /\ 2 \notin DOMAIN f
        /\ f' = f @@ (2 :> [a |-> <<1>>, k |-> 1])
        /\ g' = f @@ (2 :> [a |-> <<1>>, k |-> 1])
        /\ q' = Append(q, <<2, 2>>)
Set(i) == /\ f' = [f EXCEPT ![i].k = n, ![i].a = <<n>>]
          /\ g' = Row(g, i, [a |-> <<n>>, k |-> n])
          /\ q' = [q EXCEPT ![i][1] = n]
Next == n < 5 /\ n' = n + 1 /\ (Grow \/ \E i \in 1..3 : Set(i))
Same == /\ f = g
        /\ \A i \in DOMAIN f : f[i].a = g[i].a /\ (f[i].a = <<>> <=> Len(g[i].a) = 0)
        /\ Len(q) = (IF 2 \in DOMAIN f THEN 2 ELSE 1)
        /\ 2 \in DOMAIN f => q[2][2] = 2
====
"#;

/// Two entries one step replaces, kept apart from `last`, which the view leaves out
const SEEN: &str = r#"---- MODULE Seen ----
EXTENDS Integers, Sequences
VARIABLES net, copy, last, turn
P == 1..2
Put(f, p, q, v) == [i \in P |-> [j \in P |-> IF i = p /\ j = q THEN v ELSE f[i][j]]]
Init == /\ net = [p \in P |-> [q \in P |-> <<>>]]
        /\ copy = net
        /\ last = 0
        /\ turn = 0
Send(p, q) == /\ net[p][q] = <<>>
              /\ net' = [net EXCEPT ![p][q] = Append(@, turn % 2)]
              /\ copy' = Put(copy, p, q, <<turn % 2>>)
Take(p, q) == /\ net[p][q] # <<>>
              /\ net' = [net EXCEPT ![p][q] = Tail(@), ![q][p] = <<1, 1>>]
              /\ copy' = Put(Put(copy, p, q, Tail(copy[p][q])), q, p, <<1, 1>>)
Next == /\ turn < 4
        /\ turn' = turn + 1
        /\ \E p, q \in P : last' = p /\ (Send(p, q) \/ Take(p, q))
Same == net = copy /\ \A p, q \in P : net[p][q] = copy[p][q]
Seen == <<net, turn>>
====
"#;

const CHECKS: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// `name` holds in every storage mode on both CPU backends, with these counts
fn holds(name: &str, tla: &str, cfg: &str, want: (u64, u64, u64)) {
    let dir = tempfile::tempdir().expect("temp dir");
    check_all_modes(
        dir.path(),
        name,
        tla,
        &format!("{CHECKS}{cfg}"),
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(v), want, "{at}: {v}");
        },
    );
}

#[test]
fn nested_updates_change_only_the_entries_they_name() {
    holds(
        "Nested",
        NESTED,
        "INVARIANTS Same Typed\nCONSTANTS P = {1, 2} Turns = 2\nPROPERTY Moved\n",
        (31, 51, 3),
    );
}

#[test]
fn nested_updates_agree_under_symmetry() {
    holds(
        "Nested",
        NESTED,
        "INVARIANTS Same Typed\nCONSTANTS a = a b = b P = {a, b} Turns = 3\nSYMMETRY Sym\n",
        (70, 146, 4),
    );
}

#[test]
fn updates_of_absent_entries_change_nothing() {
    holds("Gone", GONE, "INVARIANT Same\n", (76, 151, 6));
}

/// A compact search refuses a VIEW, so the exact one alone runs
#[test]
fn nested_updates_agree_under_a_view() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = format!("{CHECKS}INVARIANT Same\nVIEW Seen\n");
    let (spec, conf) = write_spec(dir.path(), "Seen", SEEN, &cfg);
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (142, 245, 5), "{backend}: {v}");
    }
}

#[test]
fn a_nested_entry_that_breaks_an_invariant_is_found() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = format!("{CHECKS}INVARIANTS Same Short\nCONSTANTS P = {{1, 2}} Turns = 3\n");
    check_all_modes(dir.path(), "Nested", NESTED, &cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Short", "{at}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 3, "{at}: {v}");
        let last = &trace[2]["vars"];
        assert_eq!(last["net"], last["copy"], "{at}: {v}");
    });
}
