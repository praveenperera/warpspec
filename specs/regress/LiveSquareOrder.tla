---- MODULE LiveSquareOrder ----
\* TLC evaluates [A]_y's A before it compares y, so the step x = 0 -> 1, which leaves y
\* unchanged, divides by zero in A's IF on the stutter test (TLC exits 255); <<A>>_y compares
\* y first and never evaluates A there
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 0
A == IF x' = x THEN 1 \div (x' - x) = 1 ELSE x' = 2
Square == <>[][A]_y
Angle == []<><<A>>_y
====
