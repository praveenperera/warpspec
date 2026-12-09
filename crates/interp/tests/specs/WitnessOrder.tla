---- MODULE WitnessOrder ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF \E s \in ((SUBSET {2}) \cup (SUBSET {1})):
                 IF s = {2} THEN TRUE ELSE IF s = {1} THEN (1 \div x) = 0 ELSE FALSE
        THEN x' = x ELSE x' = 1
====
