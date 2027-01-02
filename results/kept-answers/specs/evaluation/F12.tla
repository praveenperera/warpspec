---- MODULE F12 ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == [y \in {1} |-> Assert(x # 0, "boom")] \in [{1} -> BOOLEAN]
====
