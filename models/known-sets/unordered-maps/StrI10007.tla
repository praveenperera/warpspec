---- MODULE StrI10007 ----
EXTENDS Integers, TLC
VARIABLE x
S == {<<(k * 7919) % 10007, IF k % 2 = 0 THEN "a" ELSE "b">> : k \in 1..10006}
Init == x \in S
Next == UNCHANGED x
====
