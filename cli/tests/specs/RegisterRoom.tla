---- MODULE RegisterRoom ----
\* Init's state and its first fifteen successors fill a table of 16 slots, so successor 16
\* finds no room; successor 17 sets register 1, which Inv reads, so TLC, which checks each
\* successor as Next generates it, finds Inv false on x = 16 and never on any later state
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x = 0 /\ \E i \in 1..20 : x' = i /\ (IF i = 17 THEN TLCSet(1, 1) ELSE TRUE)
Inv == ~(x = 16 /\ TLCGet(1) = 0)
====
