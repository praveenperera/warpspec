---- MODULE FinitenessUnknownEmpty ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (IsFiniteSet([{} -> (Nat \ Nat)])) ELSE TRUE
====
