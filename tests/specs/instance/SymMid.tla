---- MODULE SymMid ----
\* A named instance of SymOps inside a module that is itself instantiated
EXTENDS Naturals
CONSTANT C
VARIABLE w
O == INSTANCE SymOps WITH K <- C + 1, v <- w
Step == O!Bump
Sum(a, b) == O!++(a, b)
====
