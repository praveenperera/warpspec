---- MODULE Big ----
\* A numeral past TLC's integers, which TLC rejects before it computes a state, though
\* Init never uses it
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Unused == 2147483648
====
