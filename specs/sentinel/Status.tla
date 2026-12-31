---- MODULE Status ----
EXTENDS Naturals, TLC
CONSTANT V
Perms == Permutations(V)
VARIABLE status
Keys == V \X (1..1) \X (1..1)
Init == status = [t \in Keys |-> "none"]
Add == \E v \in V, s,b \in 1..1 :
    /\ status[<<v,s,b>>] = "none"
    /\ status' = [t \in Keys |-> IF t[1] = v /\ t[2] = s /\ t[3] = b THEN "valid" ELSE status[t]]
Mark == \E v \in V, s,b \in 1..1 :
    /\ status[<<v,s,b>>] = "valid"
    /\ status' = [status EXCEPT ![<<v,s,b>>] = "done"]
Next == Add \/ Mark
====
