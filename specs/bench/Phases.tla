---- MODULE Phases ----
EXTENDS Naturals, TLC
CONSTANT Procs
VARIABLE phase
Init == phase = [p \in Procs |-> 0]
Next == \/ \E p \in Procs : phase[p] < 15 /\ phase' = [phase EXCEPT ![p] = @ + 1]
        \/ UNCHANGED phase
TypeOK == phase \in [Procs -> 0..15]
Symmetry == Permutations(Procs)
Spec == Init /\ [][Next]_phase
====
