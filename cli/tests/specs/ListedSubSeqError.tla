---------------------------- MODULE ListedSubSeqError ----------------------------
(* A sequence typed by a listed set, as in ListedSeqOps, cut past its end. *)
EXTENDS Naturals, Sequences
VARIABLES log, cut
Vals == 0..2
Logs == {l \in UNION {[1..n -> Vals] : n \in 0..3} :
             \A i, j \in 1..Len(l) : i # j => l[i] # l[j]}
Init == log = << >> /\ cut = 0
Grow(v) == /\ \A i \in 1..Len(log) : log[i] # v
           /\ log' = Append(log, v) /\ UNCHANGED cut
Cut == /\ cut < 3 /\ cut' = cut + 1 /\ UNCHANGED log
\* SubSeq(log, 1, cut) with cut above Len(log), an error TLC reports from Sequences
Trim == /\ log' = SubSeq(log, 1, cut) /\ UNCHANGED cut
Next == Cut \/ Trim \/ (\E v \in Vals : Grow(v))
TypeOK == log \in Logs /\ cut \in 0..3
==================================================================================
