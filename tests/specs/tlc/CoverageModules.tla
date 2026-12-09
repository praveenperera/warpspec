---- MODULE CoverageModules ----
\* TLC's coverage lists the root module's actions first, then each module it extends in the
\* order it names them, by line within each
EXTENDS CoverageFromB, CoverageFromA
Init == x = 0
Here == x' = 4
Next == Second \/ Here \/ Third \/ First
====
