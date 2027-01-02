---- MODULE PrintBesideFairness ----
EXTENDS Integers, TLC

VARIABLES x, y

Init == x = 0 /\ y = 0
Step == x < 2 /\ x' = x + 1 /\ y' = y
Say == PrintT(<<"say", x>>) /\ y' = 1 - y /\ x' = x
Next == Step \/ Say
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Step)
Live == <>(x = 2)
====
