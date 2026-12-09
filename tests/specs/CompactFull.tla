---- MODULE CompactFull ----
\* 300,001 initial states, the last of which fails the invariant. A compact search with a
\* 16-bucket set and a 2^16-state candidate buffer drains its first 262,144 misses into the
\* set, which fills, before it seeds the state that fails, so the level that fills the set
\* also fails the invariant
EXTENDS Naturals

VARIABLE x

Small == x /= 300000

Init == x \in 0..300000

Next == UNCHANGED x
====
