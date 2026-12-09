---- MODULE DeadOnly ----
\* Next is the only action and never enabled, which TLC's coverage lists at 0:0
VARIABLE x
Init == x = 0
Next == FALSE /\ x' = x
====
