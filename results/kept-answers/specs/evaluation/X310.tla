---- MODULE X310 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == SubSeq(<<1>>, 1, x + 5) \in {<<1>>}
====
