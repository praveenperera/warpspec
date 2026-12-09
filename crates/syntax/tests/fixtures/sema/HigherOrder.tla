---- MODULE HigherOrder ----
EXTENDS Naturals
Apply(F(_), x) == F(x)
Twice(F(_, _), x) == F(x, x)
Inc(n) == n + 1
A == Apply(Inc, 1)
B == Apply(LAMBDA n : n * 2, 3)
C == Twice(+, 4)
D == Twice(LAMBDA a, b : a - b, 4)
CONSTANT Op(_, _)
E == Twice(Op, 1)
====
