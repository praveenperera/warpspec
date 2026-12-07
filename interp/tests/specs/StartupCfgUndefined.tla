---- MODULE StartupCfgUndefined ----
EXTENDS Integers, TLC
VARIABLE x

CONSTANT Bad
Init == x = 0
Next == x' = x
Spec == FALSE /\ Init /\ [][Next]_x
====
