---- MODULE ParamPrimed ----
\* an operator parameter bound to x' assigns it
VARIABLE x
Set(p) == p = 1
Init == x = 0
Next == Set(x')
Inv == (ENABLED Set(x')) /\ x = 0
====
