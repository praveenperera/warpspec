---- MODULE X307 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == [y \in {1} |-> ToString({Nat, STRING})] \in [{1} -> {"2"}]
====
