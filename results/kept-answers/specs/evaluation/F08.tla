---- MODULE F08 ----
EXTENDS Naturals
VARIABLE x
Pick == CHOOSE E \in SUBSET (1..70) : E # {}
Init == x = 0
Next == x' = x
Inv == Pick = {1}
====
