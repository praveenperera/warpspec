---- MODULE Dumps ----
\* A small cycle whose states hold sets, sequences and records, for the state and trace dumps
\* tests/tlc.rs compares byte for byte with TLC's
EXTENDS Naturals, Sequences
VARIABLES a, r, s, w
Init == a = 0 /\ w = <<>> /\ r = [k |-> "p"] /\ s = {}
Step == a < 2 /\ a' = a + 1 /\ w' = Append(w, a) /\ s' = s \cup {a} /\ UNCHANGED r
Back == a = 2 /\ a' = 0 /\ w' = <<7>> /\ r' = [k |-> "q"] /\ UNCHANGED s
Next == Step \/ Back
Begin == Init
Spec == Begin /\ [][Next]_<<a, w, r, s>> /\ WF_<<a, w, r, s>>(Next)
Small == a < 2
Five == <>(a = 5)
====
