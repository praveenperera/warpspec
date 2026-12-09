---- MODULE OpArgBare ----
EXTENDS Naturals
F(op(_,_)) == op(1, 2)
A == F(+)
====
