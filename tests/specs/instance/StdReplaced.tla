---- MODULE StdReplaced ----
\* Every use reads the Len in its scope, and the cfg's Applied <- Len the one TLC computes in
\* Java, which the INSTANCE of Sequences puts over this module's own
VARIABLE x
CONSTANT Applied(_)
Q == INSTANCE Sequences
I == INSTANCE CopyLib
Len(s) == 42
Use(F(_), s) == F(s)

ASSUME /\ Len(<<1>>) = 42 /\ Q!Len(<<1>>) = 1 /\ I!LenRead = 2
       /\ Applied(<<1>>) = 1
       /\ Use(Len, <<1>>) = 42 /\ Use(Q!Len, <<1>>) = 1

Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Inv == Applied(<<x>>) = 1 /\ Len(<<x>>) = 42
====
