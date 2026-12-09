---- MODULE WidenCount ----
\* x has no type bound, so its encoding starts at --int-bits' 5 bits (0..31) and a run
\* past 31 widens it until the 101 states TLC finds fit
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 100 /\ x' = x + 1
====
