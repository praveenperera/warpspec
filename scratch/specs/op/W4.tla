---- MODULE W4 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [p \in P |-> {}]
Next == \E p \in P : Cardinality(x[p]) < 300 /\ x' = [x EXCEPT ![p] = 1..(Cardinality(@) * 2 + 1)]
Inv == \A p \in P : Cardinality(x[p]) < 600
Sym == Permutations(P)
====
