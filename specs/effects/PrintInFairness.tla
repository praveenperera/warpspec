---- MODULE PrintInFairness ----
EXTENDS Integers, TLC

VARIABLE x

Init == x = 0
Step == PrintT(<<"step", x>>) /\ x < 2 /\ x' = x + 1
Next == Step
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(x = 2)
====
