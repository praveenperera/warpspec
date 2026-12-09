---- MODULE PostLeak ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Q == Helper
====
