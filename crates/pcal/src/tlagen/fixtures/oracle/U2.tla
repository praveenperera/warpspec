---- MODULE U2 ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm U2
variables alpha_variable = 0, beta_variable = 1, gamma_variable = 2, delta_variable = 3,
          epsilon_variable = 4, zeta_variable = 5, eta_variable = 6, theta, q = <<>>;
define
  Sum == alpha_variable + beta_variable
  Ok == /\ Sum >= 0
        /\ q = q
end define;

procedure Add(amount = 0)
variable old = amount;
begin
  a1: alpha_variable := alpha_variable + amount;
      if amount > 1 then theta := amount end if;
  a2: return;
end procedure;

begin
  s1: call Add(5);
  s2: assert alpha_variable + beta_variable + gamma_variable + delta_variable > epsilon_variable;
  s3: alpha_variable := alpha_variable + 1; beta_variable := alpha_variable;
      q := Append(q, alpha_variable = 1);
  s4: while alpha_variable < 3 do
        either alpha_variable := alpha_variable + 1
        or skip
        or beta_variable := 0; gamma_variable := 1
        end either;
      end while;
end algorithm *)
====
