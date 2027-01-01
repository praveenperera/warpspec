---- MODULE Post ----
EXTENDS Naturals, TLC
CONSTANT Limit
VARIABLE x
Two == 2
Init == x = 0
Next == x < Limit /\ x' = x+1
Safe == x < Limit
Done == TLCGet("distinct") = Limit + 1
====
