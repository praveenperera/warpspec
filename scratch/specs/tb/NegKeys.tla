---- MODULE NegKeys ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
K == {3 * i : i \in -40..40}
Init == x = [k \in K |-> -k]
Next == \E k \in {-120, 0, 120} : x' = [x EXCEPT ![k] = IF @ = 5 THEN -5 ELSE 5]
Inv == DOMAIN x = K
====
