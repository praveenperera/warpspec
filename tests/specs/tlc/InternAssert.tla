---- MODULE InternAssert ----
\* a false Assert inside a \A over an interned set stops the run as TLC's Assert (exit 14)
EXTENDS Naturals, Sequences, TLC
VARIABLE q
Init == q = << <<0>>, <<0>> >>
Next == /\ q' = q
        /\ (\A i \in DOMAIN q : Assert(i < 2, "too far"))
TypeOK == q \in Seq(Seq(Nat))
====
