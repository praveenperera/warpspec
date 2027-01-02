---- MODULE F11 ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == [y \in {1} |-> TLCEval(1 \div x)] \in [{1} -> {2}]
====
