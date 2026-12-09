---- MODULE SortSeqVariable ----
\* A variable named after a TLC operator, which a cfg may not replace (exit 151)
EXTENDS Naturals
VARIABLE SortSeq
Small == 1
Init == SortSeq = 0
Next == SortSeq' = 1 - SortSeq
====
