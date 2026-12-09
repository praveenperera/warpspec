---- MODULE CoverageOuter ----
\* TLC's coverage lists actions by where they are defined, an instance's where the spec
\* names the instance, whatever order Next takes them in
EXTENDS Naturals
VARIABLE x
I == INSTANCE CoverageInner
Init == x = 0
Back == x = 2 /\ x' = 0
Aaa == x = 1 /\ x' = 2
Next == Back \/ I!Zed \/ Aaa
====
