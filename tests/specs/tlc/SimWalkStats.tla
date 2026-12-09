---- MODULE SimWalkStats ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Short == x = 0 /\ x' = 2
Long == x < 2 /\ x' = x + 1
Next == Short \/ Long
Meters == PrintT(<<TLCGet("stats").generated, TLCGet("stats").traces, TLCGet("stats").levelmean, TLCGet("stats").levelvariance>>)
VarianceZero == TLCGet("stats").levelvariance = 0
\* TLC's walks from x = 0 reach x = 2 in one step or two, so their levels vary
====
