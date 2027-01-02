---- MODULE KeyWidths ----
\* Functions over 64, 65 and 129 keys, whose domains take one word, two and three. Each step
\* changes the last key of each, and the last one leaves their sum at 9, which Inv forbids
EXTENDS Naturals, FiniteSets
VARIABLES a, b, c, n
K == (0..2) \X (1..43)
Init == /\ a = [i \in 0..63 |-> 0]
        /\ b = [i \in 0..64 |-> 0]
        /\ c = [k \in K |-> 0]
        /\ n = 0
Next == \E i \in {0, 1} :
        /\ n < 4
        /\ n' = n + 1
        /\ a' = [a EXCEPT ![63 * i] = @ + 1]
        /\ b' = [b EXCEPT ![64 * i] = @ + 1]
        /\ c' = [c EXCEPT ![<<2 * i, 42 * i + 1>>] = @ + 1]
Same == [i \in 0..64 |-> IF i = 64 THEN b[64] ELSE b[i]] = b
Inv == /\ a[63] + b[64] + c[<<2, 43>>] < 9
       /\ Cardinality(DOMAIN b) = 65
       /\ DOMAIN c = K
       /\ Same
====
