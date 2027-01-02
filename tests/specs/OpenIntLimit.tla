---- MODULE OpenIntLimit ----
\* Nothing proves a bound of x or y, so the compiled search gives them the room of --int-bits.
\* y passes 31 on the way to the 51st state, x = 50 and y = 10, where TLC finds Inv false
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x' = y /\ y' = IF x = 39 THEN 0 ELSE x + 2
Inv == x + y # 60
====
