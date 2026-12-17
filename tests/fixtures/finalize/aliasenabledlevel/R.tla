---- MODULE R ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
A == [x |-> x, lvl |-> TLCGet("level"), en |-> ENABLED (Next /\ TLCGet("level")' = 1), en2 |-> ENABLED (Next /\ TLCGet("level")' = TLCGet("level") + 1)]
====
