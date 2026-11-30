import Statements

/-!
# The entry theorems

A doc comment line that begins `theorem.` in prose is not a declaration, and neither is an indented
`theorem`, so the generator counts neither.
-/

theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

  theorem indented_is_no_declaration : True := trivial

lemma New.zeros_on_line : DirichletLZerosOnLine := by
  intro N _ χ s h_pos h_lt h_zero
  trivial

lemma New.zeta_zeros_on_line : RiemannZetaZerosOnLine := New.zeros_on_line

lemma New.zeros_on_line : True := trivial

lemma primed' : True := trivial
