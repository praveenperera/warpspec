---- MODULE SpecAction ----
\* an action conjunct of the SPECIFICATION outside [][Next]_v, which TLC refuses rather
\* than check as Init
EXTENDS Integers
VARIABLE x
Act == (x = 0) /\ (x' = 0)
====
