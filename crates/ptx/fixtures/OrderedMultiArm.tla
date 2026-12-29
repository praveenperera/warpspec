---- MODULE OrderedMultiArm ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ FALSE /\ x' = 9
        \/ x' = 1
        \/ x' = 1
        \/ \E i \in 1..3 : x' = i
        \/ x' = 1 \div (x - x)
Keep == x # 2
Safe == x # 2
====
