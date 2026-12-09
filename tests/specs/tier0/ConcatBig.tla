---- MODULE ConcatBig ----
\* One state holding the length of a sequence doubled 22 times, to 4194304 entries. TLC:
\* 1 distinct state, 2 generated, depth 1, none queued
EXTENDS Naturals, Sequences
RECURSIVE D(_, _)
D(s, n) == IF n = 0 THEN s ELSE D(s \o s, n - 1)
VARIABLE x
Init == x = Len(D(<<1>>, 22))
Next == UNCHANGED x
Inv == x = 4194304
====
