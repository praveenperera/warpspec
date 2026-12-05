---- MODULE LiveCdotFair ----
\* ENABLED <<A \cdot B>>_x compares x after B with x after A, not with the current state
EXTENDS Integers
VARIABLE x
Init == x = 0
A == x' = 1
B == x' = x
NextOne == x' = 1
Stalls == Init /\ [][NextOne]_x /\ WF_x(A \cdot B)
Up1 == x < 4 /\ x' = x + 1
Up == x' = x + 1
NextTwo == x < 4 /\ x' = x + 2
Climbs == Init /\ [][NextTwo]_x /\ WF_x(Up1 \cdot Up)
Reaches1 == <>(x = 1)
Reaches3 == <>(x = 3)
Reaches4 == <>(x >= 4)
====
