---- MODULE Triple ----
EXTENDS Naturals
VARIABLE f
Keys == (1..2) \X {1} \X {1}
Init == f = [t \in Keys |-> FALSE]
Next == \E k \in Keys : f' = [f EXCEPT ![k] = TRUE]
OK == \A k \in Keys : f[k] \in BOOLEAN
Always == []<>OK
====
