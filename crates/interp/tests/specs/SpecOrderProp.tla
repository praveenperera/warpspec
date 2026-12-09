---- MODULE SpecOrderProp ----
VARIABLE x
P == FALSE
Spec == FALSE /\ x = 0 /\ [][x' = x]_x
====
