---- MODULE W6 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = <<>>
Next == Len(x) < 9 /\ x' = Append(x, 1..(Len(x) * 30))
Inv == TRUE
====
