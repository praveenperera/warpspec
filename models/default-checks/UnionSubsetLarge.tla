---- MODULE UnionSubsetLarge ----
EXTENDS Integers, Naturals
ASSUME CHOOSE s \in UNION {SUBSET (1..30)} : TRUE = {}
====
