---- MODULE FnCard ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [k \in 1..30 |-> {}]
Next ==
  \E k \in {1, 30}, c \in 1..2 : Cardinality(x[k]) < 2 /\ x' = [x EXCEPT ![k] = @ \cup {<<c, c * 1000>>}]
Inv == \A k \in 1..30 : Cardinality(x[k]) <= 2
====
