---- MODULE ArithmeticLimit ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == x + 2147483647 > 0 /\ UNCHANGED x
====
