---- MODULE ParamView ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x' = x + 1 /\ UNCHANGED y
R(p, q) == [z |-> p, a |-> q]
V == R(x, y)
Inv == x < 2
====
