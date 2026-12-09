---- MODULE RuntimeChunks ----
\* Fan sets register 0 to x before it builds x's four successors, and Inv reads it back: a
\* successor must have its invariant checked as Next generates it, before a later state's
\* TLCSet, even when the fingerprint table has no room for it yet (4,096 slots to start, and
\* a level of 8,000 new states)
EXTENDS Naturals, TLC
VARIABLES x, y
ASSUME TLCSet(0, 0)
TypeOK == x \in 1..2000 /\ y \in 0..4
Init == x \in 1..2000 /\ y = 0
Fan == y = 0 /\ TLCSet(0, x) /\ y' \in 1..4 /\ UNCHANGED x
Stay == y # 0 /\ UNCHANGED <<x, y>>
Next == Fan \/ Stay
Inv == x # 600 \/ y # 1 \/ TLCGet(0) # 600
====
