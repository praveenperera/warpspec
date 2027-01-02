---- MODULE FilterSubsetLarge ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE s \in {t \in SUBSET (1..30) : TRUE} : TRUE) = {}
====
