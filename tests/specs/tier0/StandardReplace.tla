---- MODULE StandardReplace ----
\* The cfg replaces the standard Seq and Nat wherever the spec names them, its ASSUME and a
\* filter tested for membership too: with neither replaced the sequences are unbounded
EXTENDS Naturals, Sequences
CONSTANT Max
ASSUME Max \in Nat
Short(S) == UNION {[1 .. n -> S] : n \in 0 .. Max}
Small == 0 .. Max
VARIABLE s
Init == s = <<>>
Next == \/ \E t \in Seq(Nat) : Len(t) = Len(s) + 1 /\ SubSeq(t, 1, Len(s)) = s /\ s' = t
        \/ Len(s) = Max /\ UNCHANGED s
Inv == s \in {t \in Seq(Nat) : \A i \in DOMAIN t : t[i] <= Max}
====
