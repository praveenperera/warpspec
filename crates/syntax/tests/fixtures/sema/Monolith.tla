---- MODULE Monolith ----
EXTENDS MonolithBase
I == INSTANCE MonolithInst WITH c <- 1
Use == I!Twice + Base
====
TLC writes trace-explorer modules after the root module

---- MODULE MonolithInst ----
EXTENDS Naturals
CONSTANT c
Twice == c + c
====
----- MODULE MonolithBase -----
EXTENDS Naturals
Base == 3
=====
