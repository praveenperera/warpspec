---- MODULE NestBase ----
EXTENDS Naturals
VARIABLE x
F(a) == a + x
Fair == WF_x(x' = x + 1)
====
