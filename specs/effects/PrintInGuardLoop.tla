---- MODULE PrintInGuardLoop ----
EXTENDS Naturals, TLC
VARIABLES seen, n
Init == seen = {} /\ n = 0
Odd(m) == PrintT(<<"test", m, n>>) /\ m % 2 = 1
Next == /\ n < 4
        /\ seen' = seen \cup {n}
        /\ n' = IF \E m \in seen : Odd(m) THEN n + 2 ELSE n + 1
====
