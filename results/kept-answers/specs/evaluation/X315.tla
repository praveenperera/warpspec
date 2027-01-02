---- MODULE X315 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == TLCEval(TLCEval(1 \div x)) = 1
====
