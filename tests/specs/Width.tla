---- MODULE Width ----
\* a state of 515 words at --int-bits 32, past the 512 the model ABI's drivers take
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..1030 |-> 0]
Next == x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
====
