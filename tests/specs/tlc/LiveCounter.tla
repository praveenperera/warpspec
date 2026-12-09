---- MODULE LiveCounter ----
\* A counter that climbs to 3 and resets, whose PROPERTIES `-simulate` checks on each behavior
\* it walks; fair, so every one holds
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Inc == x < 3 /\ x' = x + 1
Reset == x = 3 /\ x' = 0
Next == Inc \/ Reset
Fair == Init /\ [][Next]_vars /\ WF_vars(Next)
ReachesThree == <>(x = 3)
InfOftenZero == []<>(x = 0)
ZeroLeadsToThree == (x = 0) ~> (x = 3)
Steps == [][x' = x + 1 \/ x' = 0]_vars
====
