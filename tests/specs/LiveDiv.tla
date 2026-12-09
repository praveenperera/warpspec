---- MODULE LiveDiv ----
\* Its initial state violates StartsHigh, and its step divides by zero: TLC reports the
\* property before it takes any step
EXTENDS Naturals

VARIABLE x

Init == x = 0

Next == x' = 1 \div x

Spec == Init /\ [][Next]_x

StartsHigh == x >= 1
====
