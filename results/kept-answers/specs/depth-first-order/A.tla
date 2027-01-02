---- MODULE A ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Step == \E S \in {{1, 2}} : \E i \in S : x = 0 /\ x' = IF i = 2 THEN i + <<5>>[2] ELSE i
Next == Step
Inv == x # 1
====
