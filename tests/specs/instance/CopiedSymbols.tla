---- MODULE CopiedSymbols ----
\* A LOCAL + and Len of CopyWrap reach neither what CopyWrap's instance of CopyLib copies nor
\* this module, whose own + a WITH substitution passes on
EXTENDS CopyWrap
VARIABLE x
a + b == 8
Q == INSTANCE PlusConst WITH ** <- +

ASSUME Read = 3 /\ LenRead = 2 /\ Plus = 7 /\ LocalLen = 9 /\ StdLen = 2
ASSUME 1 + 1 = 8 /\ Q!Read(1, 1) = 8

Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Inv == Q!Read(x, x) = 8 /\ x + 0 = 8 /\ Read = 3
====
