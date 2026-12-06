---- MODULE FiniteDisagrees ----
EXTENDS Naturals, FiniteSets
VARIABLES x, s

Init == x = 0 /\ s = "a"
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED s
\* TLC's IsFiniteSet answers for the set {x, s} without sorting it, so the invariant fails on
\* the initial state, where sorting would stop comparing 0 with "a"
Inv == ~IsFiniteSet({x, s})
====
