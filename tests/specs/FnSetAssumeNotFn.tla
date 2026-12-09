---- MODULE FnSetAssumeNotFn ----
EXTENDS Naturals
VARIABLE x
\* TLC stops on testing a number against a set of functions, which a negation must not pass
ASSUME ~(0 \in [{1} -> {n \in Nat : n > 0}])
Init == x = 0
Next == x' = 1 - x
====
