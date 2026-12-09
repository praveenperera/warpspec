---- MODULE UsesBags ----
\* SANY's Bags does not extend TLC, so Assert is unknown: SANY exits 4
EXTENDS Bags
A == Assert(TRUE, "msg")
====
