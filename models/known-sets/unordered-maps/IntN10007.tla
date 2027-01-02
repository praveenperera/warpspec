---- MODULE IntN10007 ----
EXTENDS Integers, TLC
VARIABLE x
S == {(k * 7919) % 10007 : k \in 1..10006}
Init == x = -1
Next == x = -1 /\ x' \in S
====
