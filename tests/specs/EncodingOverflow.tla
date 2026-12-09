---- MODULE EncodingOverflow ----
\* TLC accepts it: x has no TypeOK bound, so warpspec encodes it up to 31 and x = 32 leaves the
\* encoding, an overflow warpspec reports apart from any error TLC raises
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 40 /\ x' = x + 1
====
