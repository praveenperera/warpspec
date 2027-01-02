---- MODULE F10 ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == x' = x
Inv1 == x # 0
Inv2 == [y \in {1} |-> 6 \div (x - 1)] \in [{1} -> Int]
====
