---- MODULE CopiedLocal ----
\* CopyLocal's LOCAL Len is what WITH F <- Len and an implicit Len <- Len pass on, and not what
\* the copies of a module that extends Sequences read
EXTENDS CopyLocal
VARIABLE x

ASSUME Passed = <<9, 2>> /\ Declared = 9 /\ Middle = 2 /\ Parameterized = 2 /\ Own = 9

Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Inv == Passed[2] = 2 /\ Middle = 2
====
