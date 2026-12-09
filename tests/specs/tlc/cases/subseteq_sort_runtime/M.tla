---- MODULE M ----
EXTENDS Naturals
VARIABLE x
CONSTANTS A, B, C
Init == x = 0
Next == ~({<<x = 0>>, <<2>>} \subseteq {<<1>>}) /\ x' = x
====
