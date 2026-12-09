---- MODULE ViewPressure ----
EXTENDS Integers
CONSTANT N
VARIABLE x
Init == x \in 1..N
Next == UNCHANGED x
V == 0
Safe == x > 0
====
