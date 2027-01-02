---- MODULE RandLarge ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = RandomElement(0..2147483647)
Next == x' = x
====
