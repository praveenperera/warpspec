---- MODULE Eager ----
EXTENDS Naturals, TLC, FiniteSets
CONSTANT V
Perms == Permutations(V)
VARIABLE blocks, status, records, witness, seen
Keys == V \X (1..2) \X (1..2)
Init == /\ blocks = [v \in V |-> [s \in 1..2 |-> {}]]
        /\ status = [t \in Keys |-> "none"]
        /\ records = {}
        /\ seen = [t \in Keys |-> FALSE]
        /\ witness = [k \in V \X (0..2) |-> {}]
Add == \E v \in V, s,b \in 1..2 :
    /\ b \notin blocks[v][s]
    /\ LET more == blocks[v][s] \cup {b}
           both == Cardinality(more) >= 2
       IN /\ blocks' = [blocks EXCEPT ![v] = [@ EXCEPT ![s] = more]]
          /\ status' = [t \in Keys |->
                 IF t[1] = v /\ t[2] = s /\ t[3] \in more /\ both THEN "both"
                 ELSE IF t[1] = v /\ t[2] = s /\ t[3] = b THEN "one"
                 ELSE status[t]]
          /\ records' = IF both THEN records \cup {<<v,s>>} ELSE records
Next == Add /\ UNCHANGED <<witness, seen>>
====
