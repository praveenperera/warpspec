---- MODULE Invariants ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 8192
Safe1 == x + 1 < 8193
Safe2 == x + 2 < 8194
Safe3 == x + 3 < 8195
Safe4 == x + 4 < 8196
Safe5 == x + 5 < 8197
Safe6 == x + 6 < 8198
Safe7 == x + 7 < 8199
Safe8 == x + 8 < 8200
Safe9 == x + 9 < 8201
Safe10 == x + 10 < 8202
Safe11 == x + 11 < 8203
Safe12 == x + 12 < 8204
Safe13 == x + 13 < 8205
Safe14 == x + 14 < 8206
Safe15 == x + 15 < 8207
Safe16 == x + 16 < 8208
====
