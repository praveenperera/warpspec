---- MODULE HigherScopeHelper ----
LOCAL F(v) == TRUE
Apply(G(_), v) == G(v)
Helper(v) == Apply(F, v)
====
