---- MODULE PropNameForall ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
Prop == \A i \in {1, 2} : [](x = TRUE)
====
