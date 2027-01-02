---- MODULE Mix15000 ----
EXTENDS Integers
VARIABLES b, sparse
Init == b = {0, 1} /\ sparse = {10, 15000}
Next == /\ b' = b \cup {2}
        /\ \E x \in {m \in sparse : m < 100} :
               sparse' = IF x < 12 THEN sparse \cup {x + 1} ELSE sparse
====
