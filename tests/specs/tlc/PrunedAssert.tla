---- MODULE PrunedAssert ----
\* the step to x = 2, which the CONSTRAINT prunes, fails Prop's Assert, which TLC still
\* evaluates on it and exits 14 for
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Keep == x < 2
Prop == [][Assert(x' # 2, "pruned assertion") /\ x' > x]_x
====
