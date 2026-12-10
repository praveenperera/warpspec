---- MODULE SparseStoreOverflow ----
\* Unions stored into a sparse set of a narrower member type: past the set's slots, or with a
\* record its type cannot hold, the successor stops the run as an encoding overflow rather than
\* losing a member. TLC reports TypeOK violated on that successor
EXTENDS Integers, FiniteSets
CONSTANTS Outside, Two
VARIABLES msgs, hop
TypeOK == /\ msgs \subseteq [to : 0..99, val : 0..99]
          /\ Cardinality(msgs) <= 1
          /\ hop \in -1..99
Target == IF hop # -1 THEN hop ELSE IF Outside THEN -1 ELSE 0
Init == /\ msgs = {[to |-> 1, val |-> 1]}
        /\ hop = -1
Next == /\ hop = -1
        /\ hop' = 5
        /\ msgs' = (msgs \cup {[to |-> Target, val |-> 2]})
                   \cup (IF Two THEN {[to |-> Target, val |-> 3]} ELSE {})
====
