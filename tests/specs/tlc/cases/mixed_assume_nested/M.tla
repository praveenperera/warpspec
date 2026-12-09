---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME <<1>> \notin {<<TRUE>>}
====
