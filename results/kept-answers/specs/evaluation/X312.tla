---- MODULE X312 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == [y \in {1} |-> TLCEval(Assert(x # 0, "b"))] \in [{1} -> BOOLEAN]
====
