---- MODULE RecordSetsShared ----
\* TLC compares two sets of records name by name, the sets of a shared name before it looks at the
\* next name, so a name that differs later does not hide the error of an earlier field
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 3 - x
Ints == [a : {x}, b : {1}]
Strs == [a : {"s"}, c : {1}]
Left == x = 2 => Ints # Strs
Right == x = 2 => Strs # Ints
\* the earlier names differ, so TLC compares no later field
Sooner == [b : {1}, d : {x}] # [c : {1}, d : {"s"}]
Later == [c : {1}, d : {"s"}] # [b : {1}, d : {x}]
\* the sets of the shared field are equal, so the next names decide
Same == [a : {x}, b : {1}] # [a : {x}, c : {1}]
====
