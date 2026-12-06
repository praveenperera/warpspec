---- MODULE CdotPrimeLate ----
\* A reads y' before it assigns it, which TLC raises where the read is reached: never in
\* the property, whose guard does not hold, and on the initial state under ENABLED
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (x' = 1) /\ (y' = 0)
A == x' = y' /\ y' = 0
B == x' = x /\ y' = y
Good == [][(x = 2 => (A \cdot B))]_<<x, y>>
Can == ENABLED (A \cdot B)
====
