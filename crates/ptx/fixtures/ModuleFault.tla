---- MODULE ModuleFault ----
EXTENDS Integers, Sequences
VARIABLES x, s
Init == x = 0 /\ s = <<1>>
\* x = 2 divides by zero, a standard module's error TLC exits 255 on
Div == x < 3 /\ x' = x + 6 \div (2 - x) - 6 \div (2 - x) + 1 /\ UNCHANGED s
\* Tail of the empty sequence raises in the Sequences module too
Drop == s # <<>> /\ s' = Tail(s) /\ UNCHANGED x
Again == s = <<>> /\ x = 1 /\ s' = Tail(s) /\ UNCHANGED x
Next == Div \/ Drop \/ Again
====
