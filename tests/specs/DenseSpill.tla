---- MODULE DenseSpill ----
\* Three 5-bit counters whose levels widen to thousands of states: its one packed word is its
\* own key, so the plain search keeps a dense bitmap, and a small budget makes the bitmap and
\* the frontier reach it mid-search, where the search hands its keys to the spill tier
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == \E i \in 0..31 : a' = i /\ b' = (b + a + i) % 32 /\ c' = (c + b) % 32
TypeOK == a \in 0..31 /\ b \in 0..31 /\ c \in 0..31
====
