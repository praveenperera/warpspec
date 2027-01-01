---- MODULE CopyCountBoundary ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..5
Max == /\ x = 2
       /\ \E a \in 1..693 : TRUE
       /\ \E b \in 1..31 : TRUE
       /\ \E c \in 1..151 : TRUE
       /\ \E d \in 1..331 : TRUE
       /\ x' = 0
Wide(n) == /\ \A i \in 1..n : TRUE \/ TRUE
           /\ x' = 0
Next == \/ x = 1 /\ x' = 0
        \/ Max
        \/ x = 5 /\ x' = 1 \div (x - x)
        \/ x >= 3 /\ x # 4 /\ Wide(30)
        \/ x = 4 /\ Wide(31)
====
