---- MODULE LevelInComposition ----
\* The level each side of a composition reads, primed and not, and the one after it
EXTENDS Integers, TLC
VARIABLE x
P(n) == PrintT(<<n, x, TLCGet("level"), TLCGet("level")'>>)
S == x' = x + 1
Init == x = 0
Next == x < 4 /\ ((P("a0") /\ S /\ P("a1")) \cdot (P("b0") /\ S /\ P("b1"))) /\ P("after")
====
