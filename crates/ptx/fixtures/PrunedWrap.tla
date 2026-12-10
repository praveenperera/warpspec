---- MODULE PrunedWrap ----
\* Each action appends an element past the Seq(0..1) the packed layout holds: A's successor
\* is one the CONSTRAINT reads the wrapped element of, B's one the ACTION_CONSTRAINT prunes
\* and TLC checks TypeOK on. Each slot stops on the encoding (a Next fault, with no
\* constraint flag) before either constraint reads the value.
EXTENDS Integers, Sequences
VARIABLE s, z
TypeOK == s \in Seq(0..1) /\ Len(s) <= 2 /\ z \in 0..3
Init == s = <<>> /\ z = 0
A == z = 0 /\ z' = 1 /\ s' = Append(s, z + 2)
B == z = 0 /\ z' = 3 /\ s' = Append(s, z + 3)
Next == A \/ B
Keep == s = <<>> \/ s[1] # 1
AC == z' # 3
====
