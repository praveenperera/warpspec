---- MODULE Q5 ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = {} /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ s' = s \cup (IF n = 0 THEN {[k |-> "a", h |-> <<1, 2>>]} ELSE {[k |-> "b", h |-> n, z |-> <<n>>]})
Inv == [k |-> "b", h |-> n, z |-> <<n, n, n>>] \notin s
====
