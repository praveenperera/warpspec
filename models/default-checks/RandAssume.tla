---- MODULE RandAssume ----
EXTENDS Integers, TLC
ASSUME RandomElement(0..2147483647) >= 0
====
