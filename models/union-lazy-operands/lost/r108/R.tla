---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {a, b}
W == {1, a}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 0 \/ (1..3) = ((IF x = 0 THEN (1..3) ELSE {}) \cup DOMAIN [e \in {a,1} |-> 1]))
Inv == [(W \X {}) -> BOOLEAN] \subseteq {e \in {e \in V : e \in S} : TRUE}
====
