---- MODULE PropNameForallInit ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
Prop == (x = TRUE) /\ \A i \in {1, 2} : (y = TRUE /\ x # (i = 1))
====
