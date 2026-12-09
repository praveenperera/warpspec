---- MODULE InstanceTwice ----
---- MODULE Inner ----
CONSTANT N
A == N
====
I == INSTANCE Inner WITH N <- 1, N <- 2
====
