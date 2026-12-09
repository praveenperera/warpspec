---- MODULE SpillPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..2
        \/ x \in 1..2 /\ PrintT(<<"expand", x>>) /\ x' = x + 2
TypeOK == x \in 0..4
Inv == PrintT(<<"check", x>>)
====
