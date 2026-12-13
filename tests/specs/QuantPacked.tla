---- MODULE QuantPacked ----
EXTENDS Naturals
VARIABLE s
Init == s = {}
Next == /\ s' = IF s = {} THEN 1..200 ELSE {}
        /\ (\A x, y \in s : x + y <= 400)
TypeOK == s \subseteq 1..200
Inv == /\ \A x \in s : x > 0
       /\ s = {} \/ (\E x, y \in s : x + y = 400)
====
