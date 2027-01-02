---- MODULE X314 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == ({Nat, STRING} \cup {1}) = {}
====
