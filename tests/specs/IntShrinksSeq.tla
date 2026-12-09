---- MODULE IntShrinksSeq ----
EXTENDS Naturals, Sequences
VARIABLES s, x
Init == s = [k \in 1..38 |-> 0] /\ x = 0
Next == /\ x' = IF x = 0 THEN x + 40 ELSE x
        /\ UNCHANGED s
TypeOK == s \in Seq(Nat) /\ x \in Nat
====
