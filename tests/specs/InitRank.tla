---- MODULE InitRank ----
\* Only x = 1 has a successor, yet TLC ranks both initial states together, and does when
\* x = 0 deadlocks before x = 1 is expanded (InitRankDead.cfg)
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x = 1 /\ x' = 2
====
