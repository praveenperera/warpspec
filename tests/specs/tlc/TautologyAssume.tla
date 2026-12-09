---- MODULE TautologyAssume ----
\* TLC reads the PROPERTYs and builds their tableau before it checks the ASSUMEs
EXTENDS Naturals
VARIABLE x
ASSUME FALSE
Init == x = 0
Next == UNCHANGED x
Empty == \A i \in {}: <>(x = i)
Either == TRUE \/ <>(x = 1)
Failing == TRUE \/ <>((1 \div 0) = 1)
Checked == <>(x = 1)
====
