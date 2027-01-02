---- MODULE InvOverflow ----
EXTENDS Sequences, Integers, FiniteSetsExt
VARIABLES x, q
Init == x \in 1..257 /\ q = <<1, 2>>
Next == x' = x /\ q' = IF x = 99 THEN Append(q, x * 1000000)
ELSE IF (Len(q) * x * 501) % 1000 < 2 THEN Append(q, x) ELSE q
Constraint == q[Len(q)] <= 2
Inv == Len(FoldSet(LAMBDA i, acc : acc \o q, <<>>, 1..(12 + Len(q)))) >= 28
====
