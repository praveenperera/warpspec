---- MODULE SeedVerdict ----
EXTENDS Naturals, TLC
VARIABLE x
Choice == RandomElement(0..1000)
ASSUME PrintT(Choice)
Init == x = Choice
Next == x' = x
Inv == x = 106
\* TLC draws 731 under -seed 1
====
