---- MODULE RegisterAcrossWalks ----
\* A register keeps what one random walk wrote when the next one starts
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ TLCSet(1, TLCGet(1) + 1) /\ PrintT(<<"steps", TLCGet(1)>>)
====
