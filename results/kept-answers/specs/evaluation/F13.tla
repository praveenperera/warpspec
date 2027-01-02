---- MODULE F13 ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == [y \in {1} |-> 1 \div x] \in [{1} -> Nat] /\ x' = x - 1
====
