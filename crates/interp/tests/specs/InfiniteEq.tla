---- MODULE InfiniteEq ----
\* TLC fails to list Nat \ Nat to compare it with {}
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (Nat \ Nat) # {}
====
