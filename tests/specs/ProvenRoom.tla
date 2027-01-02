---- MODULE ProvenRoom ----
\* TypeOK proves that x needs 7 bits and q 20 elements, more than the smallest --int-bits and
\* --seq-words give. TLC: 102 states generated, 101 distinct, depth 101
EXTENDS Naturals, Sequences
VARIABLES x, q
TypeOK == x \in 0..100 /\ q \in Seq(0..3) /\ Len(q) <= 20
Init == x = 0 /\ q = <<>>
Next == \/ x < 100 /\ x' = x + 1 /\ q' = IF Len(q) < 20 THEN Append(q, x % 4) ELSE q
        \/ x = 100 /\ UNCHANGED <<x, q>>
====
