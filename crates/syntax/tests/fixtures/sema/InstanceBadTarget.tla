---- MODULE InstanceBadTarget ----
---- MODULE Inner ----
A == 1
====
I == INSTANCE Inner WITH Foo <- 1
====
