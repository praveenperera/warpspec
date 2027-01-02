---- MODULE R4 ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = {} /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ s' = s \cup (IF n = 0 THEN {[k |-> "a", h |-> <<1, 2>>]} ELSE {[k |-> "b", h |-> n, z |-> <<n>>]})
Inv == \A m \in s : m \in [k : {"b"}, h : 1..3, z : Seq(1..3)] \cup [k : {"a"}, h : Seq(1..2)]
====
