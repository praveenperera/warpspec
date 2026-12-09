---- MODULE MP5 ----
EXTENDS Naturals
(* --algorithm MP5
variables x = 0;
fair process AVeryLongProcessNameForWrapping \in {"first_process_identifier", "second_process_identifier"}
begin
  first_label_name:+ x := x + 1;
  second_label_name:- x := x + 2;
  third_label_name:- x := x + 3;
  fourth_label_name:+ x := x + 4;
end process
fair process Single = <<1,
                        2>>
begin
  s1:+ x := 0;
end process
end algorithm *)
====
