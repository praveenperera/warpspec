---- MODULE StrI50021 ----
EXTENDS Integers, TLC
VARIABLE x
S == {<<(k * 7919) % 50021, IF k % 2 = 0 THEN "a" ELSE "b">> : k \in 1..50020}
Init == x \in S
Next == UNCHANGED x
====
