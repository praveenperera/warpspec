---- MODULE X308 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == Len(<<[y \in {1} |-> 1 \div x][1]>>) = 1
====
