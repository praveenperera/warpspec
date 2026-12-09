---- MODULE TextLinks ----
EXTENDS TLC, IOUtils
VARIABLE x
New == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE_NEW">>]
Tr == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "TRUNCATE_EXISTING">>]
\* CREATE_NEW finds a link that leads nowhere and makes nothing where it leads
ASSUME Serialize("a", "dangling", New) = [exitValue |-> 1, stdout |-> "", stderr |-> "Serialize error writing to the file: java.nio.file.FileAlreadyExistsException: dangling"]
\* Java writes a file it may not read without reading it
ASSUME Serialize("b", "writeonly.txt", Tr) = [exitValue |-> 0, stdout |-> "Finish writing to the file with success!", stderr |-> ""]
Init == x = 0
Next == UNCHANGED x
====
