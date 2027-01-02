---- MODULE IntN200003 ----
EXTENDS Integers, TLC
VARIABLE x
S == {(k * 7919) % 200003 : k \in 1..200002}
Init == x = -1
Next == x = -1 /\ x' \in S
====
