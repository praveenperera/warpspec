---- MODULE SparseNatFieldOverflow ----
\* msgs is typed by TypeOK's `SUBSET [id : {1, 2}, sv : Nat]`, and Next counts each member's
\* sv up to 40, past the 0..31 the default 5 bits hold: the run must stop with an encoding
\* overflow rather than wrap sv to 0, and --int-bits 6 reaches TLC's counts
EXTENDS Naturals
VARIABLE msgs
TypeOK == msgs \subseteq [id : {1, 2}, sv : Nat]
Init == msgs = {[id |-> 1, sv |-> 0], [id |-> 2, sv |-> 20]}
Next == \E m \in msgs : /\ m.sv < 40
                        /\ msgs' = (msgs \ {m}) \cup {[id |-> m.id, sv |-> m.sv + 1]}
====
