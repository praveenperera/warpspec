---- MODULE ChooseBadRange ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE f \in [1..80 -> {1, "a"}] : TRUE)[1] = 1
====
