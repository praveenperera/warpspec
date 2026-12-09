---- MODULE WorkerFailures ----
\* every initial state but x = 20000 deadlocks and x = 20000 steps to x = 20001, which fails
\* Inv, so the level's failures land on different workers and the deadlock must win on any
\* thread count
EXTENDS Naturals
VARIABLE x
Init == x \in 0..20000
Next == x = 20000 /\ x' = 20001
Inv == x # 20001
====
