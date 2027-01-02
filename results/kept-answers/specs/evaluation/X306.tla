---- MODULE X306 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == {TLCEval(1 \div x)} = {1}
====
