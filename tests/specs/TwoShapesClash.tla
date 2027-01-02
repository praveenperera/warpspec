--------------------------- MODULE TwoShapesClash ---------------------------
\* TLC tests `h` before it finds that the record has no `a`, and fails on a sequence in `1..3`
EXTENDS TwoShapes

Clash == \A m \in s : m \notin [h : 1..3, a : 1..2]
=============================================================================
