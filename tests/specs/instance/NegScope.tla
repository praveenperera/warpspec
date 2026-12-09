---- MODULE NegScope ----
\* -a applies the -. in scope where it is written: an instance's Integers negation, or this
\* module's LOCAL -.
EXTENDS Naturals
VARIABLE x
LOCAL -. a == 100 - a
Q == INSTANCE NegLib

ASSUME Q!Read + 2 = 0 /\ -3 = 97

Init == x = 0
Next == x' = (x + 1) % 3
Inv == -x = 100 - x /\ Q!Read = 0 - 2
====
