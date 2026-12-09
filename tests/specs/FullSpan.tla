---- MODULE FullSpan ----
\* x = 0 has three successors against a level table of two slots, and x = 1 fails Inv: the
\* invariant must win over the full table
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {1, 2, 3}
Inv == x # 1
====
