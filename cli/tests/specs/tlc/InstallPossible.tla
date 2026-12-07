---- MODULE InstallPossible ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x
Seen == x = 0 /\ TLCGet("config").install = ""
\* TLC reports where it is installed, never "", which warpspec does not know
====
