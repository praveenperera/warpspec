---- MODULE LivePureOrder ----
\* the first successor violates the [][A]_v property and the second raises an error: TLC
\* meets the violation first and never reaches the error, though a model with no TLC runtime
\* operator expands each level before it reports what failed
EXTENDS Integers
VARIABLE x
Init == x = 0
First == x' = 1
Bad == x' = 1 \div x
Next == First \/ Bad
Prop == [][x' # 1]_x
====
