---- MODULE ReplayDomain ----
\* f[1] is outside f's domain; TLC's replay keeps x = 3, where f[3] fails too
\* (exit 75, 3 distinct)
EXTENDS Naturals
VARIABLE x
f == [i \in {0, 2} |-> 0]
Init == x = 0
Next == x' \in {1, 3}
Inv == f[x] = 0
====
