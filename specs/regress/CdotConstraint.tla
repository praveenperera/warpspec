---- MODULE CdotConstraint ----
\* an ACTION_CONSTRAINT after A \cdot B reads the level of the step's source state, not
\* of the state A builds
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 4 /\ ((x' = x + 1) \cdot (x' = x + 1))
FirstStep == TLCGet("level") = 1
Inv == x < 4
====
