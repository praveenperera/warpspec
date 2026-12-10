---- MODULE PropNameDefArg ----
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Spec == Init /\ [][Next]_vars
x0 == <<x>>
x2(def_arg) == def_arg
x1(def_arg(_)) == def_arg([][x']_x0)
Prop == x1(x2)
====
