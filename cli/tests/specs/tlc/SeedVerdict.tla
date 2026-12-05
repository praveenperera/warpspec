---- MODULE SeedVerdict ----
EXTENDS Naturals, TLC
VARIABLE x
Choice == RandomElement(0..1000)
ASSUME PrintT(Choice)
Init == x = Choice
Next == x' = x
Inv == x = 106
\* TLC draws Choice from its own random sequence for -seed N, which warpspec's draws do not
\* reproduce: under -seed 1 TLC draws 731, so a draw under a given seed is refused
====
