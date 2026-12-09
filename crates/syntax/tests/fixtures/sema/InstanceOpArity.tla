---- MODULE InstanceOpArity ----
---- MODULE Inner ----
CONSTANT Op(_)
A == Op(1)
====
I == INSTANCE Inner WITH Op <- 1
====
