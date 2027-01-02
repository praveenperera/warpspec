---- MODULE X305 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == ToString({[y \in {1} |-> 1 \div x]}) = "a"
====
