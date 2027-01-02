---- MODULE Trace ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {i * 2 - 200 : i \in 1..200}
Next == \E j \in {0 - 198, 0, 200} : x' = (x \ {j}) \cup {j + 1}
Inv == 0 - 198 \in x \/ 200 \in x
====
