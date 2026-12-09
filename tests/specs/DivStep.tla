---- MODULE DivStep ----
\* One action reaches a state that fails Small, another divides by zero, and there is no
\* CONSTRAINT: no successor is pruned
EXTENDS Naturals

VARIABLE x

Init == x = 0

Big == x' = 2

Div == x' = 1 \div x

Next == Big \/ Div

Small == x < 2
====
