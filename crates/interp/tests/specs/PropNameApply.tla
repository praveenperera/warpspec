---- MODULE PropNameApply ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
G(p) == x = p
Prop == (y = TRUE) /\ G(FALSE)
====
