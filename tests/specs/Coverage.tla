---- MODULE Coverage ----
\* --coverage and --dump-dot fixture: the CONSTRAINT prunes some of Inc's successors, TLC
\* generates Flip's successor three times and Wait's once per value of i, and Stuck is never
\* enabled in a reachable state
EXTENDS Naturals

VARIABLES x, y

Init == x = 0 /\ y = 0

Inc == x' = x + 1 /\ UNCHANGED y
Dec == x > 0 /\ x' = x - 1 /\ UNCHANGED y
Flip == \E i \in {1, 2, 3} : x' = x /\ y' = 1 - y
Wait == \E i \in 0..x : UNCHANGED <<x, y>>
Stuck == y = 5 /\ y' = 0 /\ UNCHANGED x

Next == Inc \/ Dec \/ Flip \/ Wait \/ Stuck

Spec == Init /\ [][Next]_<<x, y>>

TypeOK == x \in 0..4 /\ y \in 0..5

Bound == x <= 3
====
