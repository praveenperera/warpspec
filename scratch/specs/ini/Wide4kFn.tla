---- MODULE Wide4kFn ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE f, k
Init == f = [i \in 1..20 |-> {}] /\ k = 0
Next ==
  k < 12 /\ k' = k + 1 /\ f' = [f EXCEPT ![k + 1] = @ \cup {k * 300, 7}]
Inv == Cardinality(f[1]) < 4
====
