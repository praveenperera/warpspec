---- MODULE PrunedShortBuffer ----
EXTENDS Naturals
VARIABLES x, bank
Init == x = 0 /\ bank = {1, 2, 3, 4}
Next == \/ x = 1 /\ x' = 1 \div (x - x) /\ UNCHANGED bank
        \/ \E i \in bank : x' = i /\ bank' = bank \ {i}
Keep == x < 2
Safe == x # 2 /\ x # 4
====
