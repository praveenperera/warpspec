---- MODULE CPair ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == DOMAIN [y \in Wide |-> y * x] = Wide
Jnv == LET f == [p \in (0..64) \X (1..64) |-> p[1] + p[2] * x] IN f[<<64, 64>>] = 64 + 64 * x
====
