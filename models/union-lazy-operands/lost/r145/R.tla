---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {a, b}
W == {1, a}
Init == x = 0
Next == x < 2 /\ x' = x + 1 
Inv == {} = (V \X {})
====
