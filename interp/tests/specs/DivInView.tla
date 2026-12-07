---- MODULE DivInView ----
EXTENDS Integers
VARIABLE x

V == 1 \div (1 - x)
Init == x = 0
Next == x' = 1
Inv == x \in 0..1
====
