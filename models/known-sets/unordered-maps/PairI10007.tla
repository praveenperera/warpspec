---- MODULE PairI10007 ----
EXTENDS Integers, TLC
VARIABLE x
S == {<<(k * 7919) % 10007, k>> : k \in 1..10006}
Init == x \in S
Next == UNCHANGED x
====
