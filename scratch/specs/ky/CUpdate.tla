---- MODULE CUpdate ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == DOMAIN [y \in Wide |-> y * x] = Wide
Jnv == LET f == [[y \in 0..5000 |-> y] EXCEPT ![4000 + x] = 7] IN f[4000 + x] = 7 /\ f[3000 + x] = 3000 + x
====
