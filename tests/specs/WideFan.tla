------------------------------ MODULE WideFan ------------------------------
\* One wide state (a 1,024-entry function) whose one step has 20,000 successors:
\* a level of wide states that the spill tier's frontier chunks and miss batches
\* must hold within a byte budget, not a count of states
EXTENDS Naturals

VARIABLE a

Init == a = [i \in 1..1024 |-> 0]

Next == a[1] = 0 /\ \E i \in 1..(20000 + a[2]) : a' = [a EXCEPT ![1] = i]
=============================================================================
