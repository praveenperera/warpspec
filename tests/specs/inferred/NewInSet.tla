---- MODULE NewInSet ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES p, n
Init == p = {{<<0, 0>>}} /\ n = 0
Next == n < 5 /\ n' = n + 1 /\ p' = {{<<n, 0>>}, {<<n, 1>>, <<0, 0>>}}
Inv == ({{<<n, 0>>}} \cap p = {}) \/ n = 0
====
