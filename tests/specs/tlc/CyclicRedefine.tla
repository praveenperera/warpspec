---- MODULE CyclicRedefine ----
\* The cfg's Op <- ReDefOp reaches Op passed as an argument too, so the call never ends
VARIABLE x
Init == x = FALSE
Op(b) == ~b
Apply(b, P(_)) == P(b)
ReDefOp(b) == Apply(b, Op)
Next == x' = Op(FALSE)
====
