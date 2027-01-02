------------------------------ MODULE TwoShapes ------------------------------
\* `s` holds records of two shapes, one of them with a sequence under the name that is an
\* integer in the other
EXTENDS Integers, Sequences

VARIABLES s, n

A(h) == [k |-> "a", h |-> h]
B(h, z) == [k |-> "b", h |-> h, z |-> z]
As == [k : {"a"}, h : Seq(1..2)]
Bs == [k : {"b"}, h : 1..3, z : Seq(1..3)]

Init == s = {} /\ n = 0
Next ==
    /\ n < 3
    /\ n' = n + 1
    /\ s' = s \cup (IF n = 0 THEN {A(<<1, 2>>)} ELSE {B(n, <<n>>)})

\* TLC answers that a record of two fields is not one of three before it tests any field
FirstShape == \A m \in s : m \in As \cup Bs
LastShape == \A m \in s : m \in Bs \cup As
OtherNames == \A m \in s : m \notin [k : {"a"}, q : 1..3]
FewerNames == \A m \in s : m.k = "b" => m \notin [k : {"b"}, h : 1..3]

\* a sequence a member has room for, at every place in the set
Held == (A(<<1, n>>) \in s) = (n = 2)
HeldLast == n > 1 => B(n - 1, <<n - 1>>) \in s
Part == ({A(<<1, n>>)} \subseteq s) = (n = 2)
\* sequences longer, and integers larger, than any member's
Longer == A(<<1, 2, 3, n>>) \notin s
LongerLast == B(n, <<n, n, n>>) \notin s
Larger == n > 0 => B(n, <<n * 70000>>) \notin s
LargerField == B(70000 + n, <<n>>) \notin s
NoneShared == {A(<<1, 2, n>>)} \cap s = {}
NoneTaken == s \ {A(<<1, 2, n>>)} = s
=============================================================================
