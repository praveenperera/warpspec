---- MODULE CApply ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == DOMAIN [y \in Wide |-> y * x] = Wide
Jnv == [y \in Wide |-> y * x][9999] = 9999 * x
====
