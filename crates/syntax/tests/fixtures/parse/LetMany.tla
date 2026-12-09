---- MODULE LetMany ----
EXTENDS Naturals
A == LET a == 1 b == 2
         c(x) == x IN c(a + b)
====
