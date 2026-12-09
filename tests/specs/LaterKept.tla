---- MODULE LaterKept ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == \/ x = 0 /\ x' \in 2..6
        \/ x = 1 /\ x' = 7
Preferred == x # 7
EarlierSeen == x # 2
====
