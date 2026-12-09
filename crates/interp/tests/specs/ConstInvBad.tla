---- MODULE ConstInvBad ----
\* a constant invariant that is FALSE
VARIABLE x
Init == x = 0
Next == x' = x
Inv == FALSE
====
