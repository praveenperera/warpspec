---- MODULE AssertMsg ----
\* TLC evaluates Assert's message even when the assertion holds
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == Assert(TRUE, 1 \div x)
====
