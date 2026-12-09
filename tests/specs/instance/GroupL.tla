---- MODULE GroupL ----
EXTENDS Naturals
LOCAL a ** b == a - b
LOCAL INSTANCE GroupPct WITH K <- 0
UseL(n) == (n ** 1) + (n %% 2)
====
