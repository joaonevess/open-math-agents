import OMAStatements.S_mo_202036

namespace ZetaAux
open OMA.S_mo_202036

lemma P_zero : P 0 = 1 := by simp [P, walks]

lemma P_one : P 1 = Polynomial.X + 2 := by
  simp [P, walks]; ring

lemma P_rec (n : ℕ) : P (n + 2) = (Polynomial.X + 2) * P (n + 1) - P n := by
  simp only [P, walks]
  ring

lemma P_eval (n : ℕ) : (P n).eval 0 = (n : ℤ) + 1 ∧ (P (n + 1)).eval 0 = (n : ℤ) + 2 := by
  induction n with
  | zero => simp [P_zero, P_one]
  | succ n ih =>
    refine ⟨by push_cast; linarith [ih.2], ?_⟩
    rw [P_rec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    rw [ih.1, ih.2]
    push_cast
    ring

lemma P_inv (n : ℕ) : P n * P (n + 2) = P (n + 1) ^ 2 - 1 := by
  induction n with
  | zero =>
    rw [P_rec, P_zero, P_one]
    ring
  | succ n ih =>
    have h1 := P_rec n
    have h2 : P (n + 3) = (Polynomial.X + 2) * P (n + 2) - P (n + 1) := P_rec (n + 1)
    show P (n + 1) * P (n + 3) = P (n + 2) ^ 2 - 1
    rw [h2]
    linear_combination ih - P (n + 2) * h1

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  refine ⟨ZetaAux.P_zero, ZetaAux.P_one, fun n => ⟨?_, ?_, ZetaAux.P_inv n⟩, ?_⟩
  · intro h
    have := (ZetaAux.P_eval n).1
    rw [h] at this
    simp at this
    omega
  · refine ⟨(OMA.S_mo_202036.P n).comp (Polynomial.X - 2), ?_⟩
    rw [Polynomial.comp_assoc, ZetaAux.P_one]
    simp
  · intro ⟨q, hq⟩
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hq
    simp at this
