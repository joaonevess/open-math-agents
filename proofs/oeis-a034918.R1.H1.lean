import OMAReductions.R_oeis_a034918_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a034918_R1.H1 := by
  intro n A i hA
  have h1 : Function.update (A i) i.rev 1 = A i + Pi.single i.rev 1 := by
    ext j
    by_cases hj : j = i.rev
    · subst hj; simp [hA]
    · simp [Function.update_of_ne hj, Pi.single_apply, hj]
  have h2 : Function.update (A i) i.rev (-1) = A i + (-Pi.single i.rev 1) := by
    ext j
    by_cases hj : j = i.rev
    · subst hj; simp [hA]
    · simp [Function.update_of_ne hj, Pi.single_apply, hj]
  rw [h1, h2, Matrix.det_updateRow_add, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  have h3 : (A.updateRow i (-Pi.single i.rev 1)).det = -(A.updateRow i (Pi.single i.rev 1)).det := by
    rw [show (-Pi.single i.rev 1 : Fin n → ℤ) = (-1 : ℤ) • Pi.single i.rev 1 by simp,
      Matrix.det_updateRow_smul]
    ring
  rw [h3]
  ring
