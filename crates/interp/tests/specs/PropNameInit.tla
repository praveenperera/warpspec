---- MODULE PropNameInit ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
Prop == (x = FALSE) /\ [](x = TRUE)
====
