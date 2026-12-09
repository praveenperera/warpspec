---- MODULE SpecLetCfg ----
\* TLC's lookup of C is the value 4 its startup gave the numeral, which cannot be a spec
\* (exit 151)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == (Init /\ LET C == 4 IN C) /\ [][Next]_x
====
