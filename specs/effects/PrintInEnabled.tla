---- MODULE PrintInEnabled ----
EXTENDS Integers, TLC

VARIABLE x

Init == x = 0
Step == PrintT(<<"step", x>>) /\ x < 2 /\ x' = x + 1
Next == Step \/ (x = 2 /\ x' = 0)
Inv == ENABLED Step \/ x = 2
====
