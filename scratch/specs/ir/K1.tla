---- MODULE K1 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 14 /\ x' = x + 1 /\ y' = (IF x = 0 THEN <<>> ELSE Append(y, x))
Inv == x < 10 \/ (1 .. Len(y) * 30) \cup {0} # {}
====
