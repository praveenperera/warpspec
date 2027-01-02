---- MODULE ChooseBadCup ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE f \in [1..80 -> BOOLEAN] \cup Nat : TRUE) = 1
====
