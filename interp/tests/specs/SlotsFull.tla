---- MODULE SlotsFull ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 9 /\ x' = x + 1
Inv == x < 5
====
