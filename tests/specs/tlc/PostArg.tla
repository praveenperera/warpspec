---- MODULE PostArg ----
\* -postCondition operators with parameters, and LOCAL ones two modules define
EXTENDS PostArgDefs, PostArgOther
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
