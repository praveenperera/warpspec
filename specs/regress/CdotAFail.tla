---- MODULE CdotAFail ----
\* The first action of \cdot fails on its second branch, after its first branch composes
\* with the second action: TLC computes all of A's successors before it evaluates B
EXTENDS Integers
VARIABLE x
Init == x = 0
A == (x' = 1) \/ (x' = 1 \div x)
B == x' = x
Next == x' = 1
Composes == [][A \cdot B]_x
CanCompose == ENABLED (A \cdot B)
====
