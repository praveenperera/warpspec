---- MODULE X301 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == Cardinality({[y \in {1} |-> 1 \div x], [y \in {1} |-> 2]}) = 1
====
