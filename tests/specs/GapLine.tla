---- MODULE GapLine ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == IF x < 20 THEN x' = x + 1 ELSE UNCHANGED x
C == x # 0
====
