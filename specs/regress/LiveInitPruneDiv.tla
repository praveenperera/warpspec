---- MODULE LiveInitPruneDiv ----
\* TLC adds the kept x = 0 to the liveness graph, where P's atom divides by zero, before it
\* checks the pruned x = 1, which fails Inv, so the run stops on the atom's error
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Bad == 1 \div x = 1
P == <>Bad
Inv == x # 1
Keep == x # 1
====
