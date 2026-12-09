---- MODULE RecursiveDecl ----
EXTENDS Naturals
RECURSIVE R(_)
R(n) == IF n = 0 THEN 0 ELSE R(n - 1)
====
