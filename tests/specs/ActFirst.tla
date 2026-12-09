---- MODULE ActFirst ----
\* Its first step violates NoStep and its second does not: TLC's dump stops at the first
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ (x' = x + 1 \/ x' = x + 2)
Spec == Init /\ [][Next]_x
NoStep == [][x' # 1]_x
====
