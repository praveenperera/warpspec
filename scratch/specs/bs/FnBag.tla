---- MODULE FnBag ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [k \in 1..20 |-> {k * 100}]
Next ==
  \E k \in {1, 20} : x[k] # {} /\ x' = [x EXCEPT ![k] = {}]
Inv == \A k \in 1..20 : Cardinality(x[k]) < 2
====
