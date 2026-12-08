---- MODULE ScopeClashHelper ----
EXTENDS Naturals
LOCAL INSTANCE ScopeClashLib
LOCAL INSTANCE SequencesExt
LOCAL Sum(f) == f[1] + f[2]
Total(f) == Sum(f)
Quad(n) == Twice(Twice(n))
Perms(s) == SetToSeqs(s)
====
