---- MODULE ScopeParam ----
EXTENDS Naturals
VARIABLE x
P(c) == INSTANCE ScopeParamInner WITH N <- c
Test == \A c \in 1..3 : P(c)!Prop
ASSUME Test
Init == x = 0
Next == x' = x
====
