---- MODULE InitSpecFalse ----
VARIABLE x
Init == x = 0
Next == x' = x
Spec == FALSE /\ Init /\ [][Next]_x

====
