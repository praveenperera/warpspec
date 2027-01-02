---- MODULE PairI200003 ----
EXTENDS Integers, TLC
VARIABLE x
S == {<<(k * 7919) % 200003, k>> : k \in 1..200002}
Init == x \in S
Next == UNCHANGED x
====
