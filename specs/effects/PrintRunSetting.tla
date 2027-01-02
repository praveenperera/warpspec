---- MODULE PrintRunSetting ----
\* Settings of the run a search reads as it goes
EXTENDS Naturals, TLC
VARIABLE x

Init == x = 0

Next ==
  /\ x < 2
  /\ x' = x + 1
  /\ PrintT(TLCGet("config").mode)
  /\ PrintT(<<x, TLCGet("config").deadlock>>)
====
