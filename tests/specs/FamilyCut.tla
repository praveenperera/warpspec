---- MODULE FamilyCut ----
EXTENDS Sequences, Naturals
VARIABLES s, x
Init == s = [j \in 1..12 |-> 1023] /\ x = 0
Next == \E i \in 0..(x + 1000) :
    /\ s' = IF i = 0 THEN Append(s, 1) ELSE s
    /\ x' = IF i = 0 THEN x ELSE 1 \div x
TypeOK == s \in Seq(0..1023) /\ x \in 0..100
Cap == Len(s) <= 12
Safe == Len(s) # 13
====
