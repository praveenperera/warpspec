---- MODULE Keyed ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Apply == [y \in Wide |-> y * x][9999] = 9999 * x
Domain == DOMAIN [y \in Wide |-> y * x] = Wide
Update == LET f == [[y \in 0..5000 |-> y] EXCEPT ![4000 + x] = 7]
         IN f[4000 + x] = 7 /\ f[3000 + x] = 3000 + x
Pair == LET f == [p \in (0..64) \X (1..64) |-> p[1] + p[2] * x]
       IN f[<<64, 64>>] = 64 + 64 * x
====
