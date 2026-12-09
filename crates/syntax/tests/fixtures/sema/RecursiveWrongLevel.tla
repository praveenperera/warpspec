---- MODULE RecursiveWrongLevel ----
RECURSIVE F(_)
G == LET F(x) == x IN 1
F(x) == x
====
