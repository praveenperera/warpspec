---- MODULE FixedLengths ----
\* ring always has three elements, so a state holds no length of it. tail has up to two and
\* keeps one. Turn writes all of ring, Swap two of its entries, and Inv fails once they are back
EXTENDS Naturals, Sequences
VARIABLES ring, tail
Init == ring = <<1, 2, 3>> /\ tail = <<0>>
Turn == /\ ring' = <<ring[2], ring[3], ring[1]>>
        /\ tail' = IF Len(tail) < 2 THEN Append(tail, ring[1] % 2) ELSE <<>>
Swap == /\ ring' = [ring EXCEPT ![1] = ring[3], ![3] = ring[1]]
        /\ tail' = Tail(tail)
Next == Turn \/ Swap
Inv == Len(ring) = 3 /\ ring # <<3, 2, 1>>
====
