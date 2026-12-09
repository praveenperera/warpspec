---- MODULE AssertErrorArg ----
\* AssertError's Java catches its argument's error, which warpspec does not reproduce
EXTENDS Naturals, TLCExt
f == [n \in 1..2 |-> n]
ASSUME AssertError("whatever TLC says", f[3])
VARIABLE x
Init == x = 0
Next == x' = x
====
