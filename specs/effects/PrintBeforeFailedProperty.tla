---- MODULE PrintBeforeFailedProperty ----
\* TLC checks the [][A]_v PROPERTIES of a step in cfg order up to the first that fails
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' \in {x + 1, x + 2}
First == [][PrintT(<<"first", x, x'>>)]_x
Fails == [][PrintT(<<"fails", x, x'>>) /\ x' # 3]_x
Never == [][PrintT(<<"never", x, x'>>) /\ x' # 3]_x
====
