----------------------- MODULE ListedSubSeqAlwaysError -----------------------
(* A listed sequence where every combination of SubSeq bounds is out of range
   (m <= k and k > max Len(log)), reached on the first step. *)
EXTENDS Naturals, Sequences

VARIABLES log

Vals == 0..1
Logs == {l \in UNION {[1..n -> Vals] : n \in 0..2} :
             \A i, j \in 1..Len(l) : i # j => l[i] # l[j]}

Init == log = << >>
Next == log' = SubSeq(log, 1, 5)
TypeOK == log \in Logs
==============================================================================
