---- MODULE CommunityExecState ----
\* A process in an invariant, which TLC starts again for each state
EXTENDS Naturals, IOUtils
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == IOExec(<<"true">>).exitValue = 0
====
