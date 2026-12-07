---- MODULE TlcEvalKeeps ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ ToString(TLCEval(1..2)) = "{1, 2}"
       /\ ToString(1..2) = "1..2"
       /\ ToString(TLCEval(<<1..2>>)) = "<<1..2>>"
       /\ ToString(TLCEval({1..2})) = "{1..2}"
       /\ ToString(TLCEval(3..2)) = "{}"
       /\ ToString(TLCEval(Nat)) = "Nat"
       /\ ToString(TLCEval(Seq({1}))) = "Seq({1})"
       /\ ToString(TLCEval(SUBSET {1})) = "{{}, {1}}"
====
