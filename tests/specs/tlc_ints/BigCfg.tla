---- MODULE BigCfg ----
\* A cfg integer past TLC's integers, which TLC fails on as it reads the cfg
EXTENDS Integers
CONSTANT C
VARIABLE x
Init == x = C
Next == x' = x
====
