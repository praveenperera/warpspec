---- MODULE DiffSubsetLarge ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE s \in (SUBSET (1..30)) \ {{}} : TRUE) = {1}
====
