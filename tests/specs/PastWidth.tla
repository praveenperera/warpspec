---- MODULE PastWidth ----
\* a state past the 512 words a compiled search holds, as each of its 1,073 entries needs more
\* than 30 bits
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..1073 |-> 2000001 * i]
Next == x[1] < 2000003 /\ x' = [x EXCEPT ![1] = @ + 1]
====
