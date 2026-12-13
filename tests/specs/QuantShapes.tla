---- MODULE QuantShapes ----
EXTENDS Integers
VARIABLES s, t
Init == s = {<<1, 2>>, <<10, 1>>} /\ t = {[i |-> 3], [i |-> 19]}
Next == /\ UNCHANGED <<s, t>>
        /\ (\E <<x,y>> \in s, r \in t : x + y + r.i = 30) = TRUE
TypeOK == s \subseteq ((1..100) \X (1..2)) /\ t \subseteq [i : 1..200]
Inv == \A <<x,y>> \in s : \E r \in t : x + y <= r.i
====
