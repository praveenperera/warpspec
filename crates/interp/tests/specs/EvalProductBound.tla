---- MODULE EvalProductBound ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Cardinality(TLCEval((1..4) \X (1..4))) = 16
====
