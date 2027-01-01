---- MODULE Eager ----
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<>>
Next == IF q = <<>> THEN q' = Append(q, [s \in {1,2} \X {2} |-> <<0>>])
                     ELSE UNCHANGED q
Safe == q \in Seq([({1,2} \X {2}) -> Seq(Nat)])
====
