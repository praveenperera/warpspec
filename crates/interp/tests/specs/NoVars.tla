---- MODULE NoVars ----
\* TLC refuses a constant INIT, which every INIT is without variables
Init == TRUE
Next == TRUE
====
