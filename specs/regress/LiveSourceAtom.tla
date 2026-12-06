---- MODULE LiveSourceAtom ----
\* []<>P's state predicate is evaluated on a state as TLC expands it, not as it finds it:
\* x = 2 divides by zero in P once it is expanded at depth 1 (TLC exits 255)
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == IF x < 2 THEN x' = x + 2 ELSE UNCHANGED x
P == x # 2 \/ 1 \div (x - 2) = 1
Goal == []<>P
====
