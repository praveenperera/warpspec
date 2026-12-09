---- MODULE StartupCached ----
EXTENDS Naturals, TLC, TLCExt, IOUtils, CSV
VARIABLE x
\* TLC computes W once at startup and keeps its value, so the ASSUME writes out.csv once;
\* A keeps the default it had then, not register 1 the ASSUME sets; and IOEnvExec finds
\* echo on the parent's PATH, not the child's. TLC: 1 distinct state, 2 generated, depth 1,
\* prints "ok\n", and out.csv holds 1
W == CSVWrite("%s", <<TLCGetOrDefault(0, 1)>>, "out.csv")
ASSUME W /\ W
A == TLCGetOrDefault(1, 0)
ASSUME TLCSet(1, 1)
ASSUME PrintT(IOEnvExec([PATH |-> "/no-such-path"], <<"echo", "ok">>).stdout)
Init == x \in {0, A}
Next == x' = x
====
