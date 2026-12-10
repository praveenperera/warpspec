---- MODULE SparseNatField ----
\* msgs is typed by TypeOK's union of record sets with fields `sv : Nat` and `d : Int`, and
\* seen by a function into sets of `[sv : Nat]`, which no invariant bounds: sparse sets whose
\* members' sv and d take --int-bits bits each, as an unbounded scalar does, moved out to the
\* 40 Init gives. Members are added, replaced and removed by value, compared with records
\* built from runtime integers, and moved from msgs into seen
EXTENDS Integers, FiniteSets
VARIABLES msgs, seen, n
Msgs == [kind : {"a"}, sv : Nat] \cup [kind : {"b"}, d : Int, to : {1, 2}]
TypeOK == /\ msgs \subseteq Msgs
          /\ seen \in [{1, 2} -> SUBSET [sv : Nat]]
          /\ n \in 0..3
Init == /\ msgs = {[kind |-> "a", sv |-> 0], [kind |-> "a", sv |-> 40]}
        /\ seen = [i \in {1, 2} |-> {}]
        /\ n = 0
Send == /\ n < 3
        /\ n' = n + 1
        /\ msgs' = msgs \cup {[kind |-> "a", sv |-> n + 1],
                              [kind |-> "b", d |-> -n, to |-> 1 + (n % 2)]}
        /\ UNCHANGED seen
Bump == /\ \E m \in msgs : /\ m.kind = "a" /\ m.sv < 5
                           /\ msgs' = (msgs \ {m}) \cup {[kind |-> "a", sv |-> m.sv + 1]}
        /\ UNCHANGED << seen, n >>
Drop == /\ \E m \in msgs : /\ m.kind = "b"
                           /\ msgs' = msgs \ {m}
                           /\ seen' = [seen EXCEPT ![m.to] = @ \cup {[sv |-> -m.d]}]
        /\ UNCHANGED n
Next == Send \/ Bump \/ Drop
Inv == /\ \A m \in msgs : m.kind = "a" => m.sv \in (0..5) \cup {40}
       /\ \A m \in msgs : m.kind = "b" => m.d \in -2..0 /\ m.to = 1 + ((-m.d) % 2)
       /\ ([kind |-> "a", sv |-> 2] \in msgs) = (\E m \in msgs : m.kind = "a" /\ m.sv = 1 + 1)
       /\ (msgs = {[kind |-> "a", sv |-> 0], [kind |-> "a", sv |-> 40]}) => n = 0
       /\ \A r \in seen[1] : r.sv \in {0, 2}
       /\ seen[2] \in {{}, {[sv |-> 1]}}
       /\ \A i \in {1, 2} : \A r \in seen[i] : [kind |-> "b", d |-> -r.sv, to |-> i] \notin msgs
       /\ Cardinality(msgs) <= 8
====
