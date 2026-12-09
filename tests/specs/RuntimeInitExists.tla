---- MODULE RuntimeInitExists ----
\* TLC checks Inv on x = 0 before Init's next state sets register 1 to 1, and fails it there
EXTENDS Naturals, TLC
VARIABLE x
Init == \E i \in {0, 1}: x = i /\ TLCSet(1, i)
Next == x' = x
Inv == TLCGet(1) = 1
====
