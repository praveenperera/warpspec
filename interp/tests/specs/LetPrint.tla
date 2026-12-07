---- MODULE LetPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET A == PrintT("once") IN A /\ A
====
