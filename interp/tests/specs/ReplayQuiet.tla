---- MODULE ReplayQuiet ----
\* f[1] is outside f's domain; TLC's replay keeps and queues x = 2, where Inv
\* holds, so the error stands (exit 76, 3 distinct, 1 queued)
EXTENDS Naturals
VARIABLE x
f == [i \in {0, 2} |-> 0]
Init == x = 0
Next == x' \in {1, 2}
Inv == f[x] = 0
====
