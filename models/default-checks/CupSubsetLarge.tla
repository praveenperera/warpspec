---- MODULE CupSubsetLarge ----
EXTENDS Integers, Naturals
ASSUME CHOOSE s \in (SUBSET (1..30)) \cup {{}} : TRUE = {}
====
