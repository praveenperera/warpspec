---- MODULE ScopeParamInner ----
EXTENDS Naturals
CONSTANT N
Prop == N + N = 2 * N
Bad == N + 1 = N
====
