---- MODULE ScopedJavaArity ----
EXTENDS Sequences, Naturals
VARIABLE x
G == 9
Init == x = 0
Next == UNCHANGED x
Inv == Len(<<x>>) = 1
====
