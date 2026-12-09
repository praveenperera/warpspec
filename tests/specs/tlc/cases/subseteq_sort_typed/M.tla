---- MODULE M ----
EXTENDS Naturals
VARIABLE x
CONSTANTS A, B, C
Init == x = 0
Next == ~({A, B} \subseteq {C}) /\ x' = x
====
