---- MODULE PropNameParam ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
x0 == <<x>>
x3(a) == a
Prop == LET x1(x2(_)) == x2([][x']_x0) IN x1(x3)
====
