---- MODULE PossibleSeed ----
\* the _POSSIBLE predicates and POSTCONDITIONs read the -seed a search was given
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Unseeded == x = 0 /\ TLCGet("config").seed # "123"
Show == PrintT(TLCGet("config").seed)
====
