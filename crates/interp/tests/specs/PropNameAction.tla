---- MODULE PropNameAction ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
Prop == (x = TRUE) /\ [][x' = x]_vars
====
