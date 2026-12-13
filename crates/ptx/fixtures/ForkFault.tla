---- MODULE ForkFault ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x = 0
        /\ \E a \in 1..1024 : a > x
        /\ \E b \in 1..1024 : b > x
        /\ \E c \in 1..1024 : c > x
        /\ x' = 1 \div x
Inv == x = 0
====
