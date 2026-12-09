---- MODULE SpecOrderInv ----
VARIABLE x
Inv == FALSE
Spec == FALSE /\ x = 0 /\ [][x' = x]_x
====
