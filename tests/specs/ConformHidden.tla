---- MODULE ConformHidden ----
\* Two paths of steps from x = 0 to x = 4, through 1 and 3 or through 2 and 3, which meet at
\* 3; Inv forbids 2, so only the first is a behavior Inv holds on
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x \in {1, 2} /\ x' = 3
        \/ x = 3 /\ x' = 4
Inv == x # 2
====
