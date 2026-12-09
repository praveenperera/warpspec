---- MODULE AutoDropsStep ----
EXTENDS Naturals, Sequences
VARIABLES s, x
Init == /\ s = [i \in 1..12 |-> IF i = 1 THEN 0 ELSE 1023]
        /\ x = 0
Start == x = 0 /\ x' = x + 40 /\ UNCHANGED s
Step == /\ x > 0 /\ Len(s) = 12
        /\ s' = IF Len(Append(s,1023)) = 13 THEN Tail(s) ELSE s
        /\ UNCHANGED x
Next == Start \/ Step
Cap == Len(s) <= 12
====
