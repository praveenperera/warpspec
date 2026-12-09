---- MODULE NoInitProp ----
VARIABLE x
P == FALSE
Spec == TRUE /\ [][x' = x]_x
====
