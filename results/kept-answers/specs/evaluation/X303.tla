---- MODULE X303 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == TLCEval([y \in {1} |-> 1 \div x]) \in [{1} -> {2}]
====
