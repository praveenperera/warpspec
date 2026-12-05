---- MODULE LiveChunkShared ----
\* more initial states than one chunk of the liveness search expands, all stepping to
\* x = 257, whose invariant TLC checks, and prints, once
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..256
Next == x' = 257
Inv == IF x = 257 THEN PrintT("check 257") ELSE TRUE
Live == <>(x = 0)
====
