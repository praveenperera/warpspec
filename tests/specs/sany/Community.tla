---- MODULE Community ----
\* extends CommunityModules, which warpspec builds in, so it needs no --lib
EXTENDS Naturals, SequencesExt, FiniteSetsExt, Functions
Doubled == SetToSeq({1, 2})
Total == SumSet({1, 2, 3})
====
