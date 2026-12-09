---- MODULE EquivNotBool ----
EXTENDS Integers
VARIABLE x
Init == x = 0
\* TLC evaluates both sides of <=> and then stops on the integer (exit 75)
Next == x' = x /\ (x <=> TRUE)
====
