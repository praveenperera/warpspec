---- MODULE QuantMaps ----
EXTENDS Naturals
VARIABLE s
Init == s = {[i |-> 1, f |-> [x \in 0..1 |-> x]], [i |-> 2, f |-> [x \in 0..1 |-> 2-x]]}
Next == UNCHANGED s
TypeOK == s \subseteq [i : 1..16, f : [0..1 -> 0..2]]
Inv == /\ \A r, t \in s : r.i = t.i => r = t
       /\ \E r \in s : r.i = 2 /\ r.f[0] = 2 /\ r.f[1] = 1
====
