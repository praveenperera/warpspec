---- MODULE EmptyFactors ----
\* A function, record or tuple set with an empty factor is finite, whatever the others hold
EXTENDS Naturals
VARIABLES f, r, p
Init == f = {} /\ r = 0 /\ p = 0
Next == f' = [{} -> Nat] /\ r' = [a : {}, b : Nat] /\ p' = {} \X Nat
====
