---- MODULE FanFill ----
\* One chunk of 1,024 states, each with 300 successors, fills a table of 2^17 slots: most of
\* the next level waits for the table to grow. 308,224 distinct states, 615,424 generated,
\* depth 2
EXTENDS Naturals
VARIABLES x, y
Init == x \in 1..1024 /\ y = 0
Next == \/ y = 0 /\ x' = x /\ y' \in 1..300
        \/ y > 0 /\ UNCHANGED <<x, y>>
TypeOK == x \in 1..1024 /\ y \in 0..300
====
