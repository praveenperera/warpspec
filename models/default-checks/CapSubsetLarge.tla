---- MODULE CapSubsetLarge ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE s \in (SUBSET (1..30)) \cap (SUBSET (1..30)) : TRUE) = {}
====
