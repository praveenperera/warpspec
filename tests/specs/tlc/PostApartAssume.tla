---- MODULE PostApartAssume ----
EXTENDS TLC
ASSUME PrintT("assumed")
P == PrintT("checked")
====
