---- MODULE LambdaArg ----
EXTENDS Naturals
F(op(_)) == op(1)
A == F(LAMBDA x : x)
====
