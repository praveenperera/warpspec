---- MODULE PropNameLambda ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
x0 == <<x>>
x1(x2(_)) == x2(FALSE)
Prop == x1(LAMBDA x3 : [][x']_x0)
====
