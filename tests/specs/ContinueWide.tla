---- MODULE ContinueWide ----
\* Five counters to 7: 32,768 states in levels of up to a few thousand, wide enough that
\* every worker expands states and finds the same successors as others
EXTENDS Naturals

VARIABLES a, b, c, d, e

TypeOK == a \in 0..7 /\ b \in 0..7 /\ c \in 0..7 /\ d \in 0..7 /\ e \in 0..7

Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0

Next == \/ a < 7 /\ a' = a + 1 /\ UNCHANGED <<b, c, d, e>>
        \/ b < 7 /\ b' = b + 1 /\ UNCHANGED <<a, c, d, e>>
        \/ c < 7 /\ c' = c + 1 /\ UNCHANGED <<a, b, d, e>>
        \/ d < 7 /\ d' = d + 1 /\ UNCHANGED <<a, b, c, e>>
        \/ e < 7 /\ e' = e + 1 /\ UNCHANGED <<a, b, c, d>>

\* fails in the 15 states two steps from Init
SumNotTwo == a + b + c + d + e # 2

\* fails in the 8 states with the first four counters at 7, the first at depth 29
NotCorner == ~(a = 7 /\ b = 7 /\ c = 7 /\ d = 7)
====
