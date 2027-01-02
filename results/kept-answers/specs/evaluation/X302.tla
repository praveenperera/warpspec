---- MODULE X302 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == [y \in {1} |-> 1 \div x] \in {[y \in {1} |-> 3]}
====
