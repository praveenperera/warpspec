---- MODULE ViewAlias ----
EXTENDS Naturals
VARIABLE x,y
Init == x = 0 /\ y = FALSE
Next == x < 2 /\ x' = x+1 /\ y' = ~y
Key == x
Show == [step |-> x+10]
Safe == x < 2
====
