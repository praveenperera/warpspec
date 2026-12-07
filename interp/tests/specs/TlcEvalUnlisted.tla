---- MODULE TlcEvalUnlisted ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ToString(TLCEval(Nat \cup {-1})) # ""
====
