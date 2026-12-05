---- MODULE ToStringFunSetNonSet ----
EXTENDS Integers, TLC
VARIABLE x

Init == x = 0
Next == UNCHANGED x
\* TLC asks the domain 1 whether it is empty, which fails on a value that is not a set
Inv == x = 0 /\ ToString([1 -> {0}]) # ""
====
