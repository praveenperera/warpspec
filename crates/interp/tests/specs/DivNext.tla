---- MODULE DivNext ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == x' = x \div 0
====
