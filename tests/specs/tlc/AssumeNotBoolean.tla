---- MODULE AssumeNotBoolean ----
\* An ASSUME that is a number: TLC cannot evaluate it as a Boolean (exit 10)
EXTENDS Naturals
VARIABLE x
ASSUME 1
Init == x = 0
Next == x' = 1 - x
====
