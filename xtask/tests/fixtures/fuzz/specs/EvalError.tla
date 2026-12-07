---- MODULE EvalError ----
\* Dividing by 2 - x fails at x = 2, a standard-module exception TLC reports with exit
\* status 255
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ 10 \div (2 - x) > 0 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == TRUE
====
