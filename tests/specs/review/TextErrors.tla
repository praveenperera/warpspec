---- MODULE TextErrors ----
EXTENDS Integers, Sequences, TLC, IOUtils
VARIABLE x
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE", "TRUNCATE_EXISTING">>]
Bad(n) == [exitValue |-> 1, stdout |-> "", stderr |-> "Deserialize error reading from the file: java.nio.charset.MalformedInputException: Input length = " \o ToString(n)]
Width == [f1 |-> 2, f2 |-> 4, f3 |-> 1, f4 |-> 1, f5 |-> 1, f6 |-> 3, f7 |-> 3, f8 |-> 1, f9 |-> 2, f10 |-> 4, f11 |-> 1, f12 |-> 1, trunc |-> 1, mid |-> 3]
ASSUME \A f \in DOMAIN Width : Deserialize(f \o ".txt", O) = Bad(Width[f])
ASSUME Serialize("new", "ro.txt", O) = [exitValue |-> 1, stdout |-> "", stderr |-> "Serialize error writing to the file: java.nio.file.AccessDeniedException: ro.txt"]
Init == x = 0
Next == UNCHANGED x
====
