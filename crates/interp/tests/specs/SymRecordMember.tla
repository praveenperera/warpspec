---- MODULE SymRecordMember ----
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
Sym == {[a |-> 1]}
====
