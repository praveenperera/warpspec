---- MODULE CutOrder ----
\* Next's Assert fails before its Append outgrows the sequence's capacity, so TLC reports the
\* Assert (exit 14), not a value outside the encoding
EXTENDS Sequences, TLC, Integers
VARIABLES s, x
Init == s = <<0, 0, 0>> /\ x = 0
Next == Assert(x = 1, "first failure") /\ s' = Append(s, 1) /\ x' = x
TypeOK == s \in Seq(Int) /\ x \in 0..1
====
