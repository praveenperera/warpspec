---- MODULE IntI50021 ----
EXTENDS Integers, TLC
VARIABLE x
S == {(k * 7919) % 50021 : k \in 1..50020}
Init == x \in S
Next == UNCHANGED x
====
