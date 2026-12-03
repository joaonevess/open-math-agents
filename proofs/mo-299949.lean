import OMAStatements.S_mo_299949

namespace ZetaAux

open Matrix

lemma diag_eq {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ) (lam : Fin r → ℝ) (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i
      = ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have := Complex.mul_conj (W i j)
  calc W i j * (lam j : ℂ) * (starRingEnd ℂ) (W i j)
      = (lam j : ℂ) * (W i j * (starRingEnd ℂ) (W i j)) := by ring
    _ = _ := by rw [this]

end ZetaAux

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW1, hW2, hd⟩
    refine ⟨Bᴴ * W, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Wᴴ * B * (Bᴴ * W) = Wᴴ * (B * Bᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (W * Wᴴ) * W := by rw [hW2]
        _ = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hW1, Matrix.one_mul]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Bᴴ * W * (Wᴴ * B) = Bᴴ * (W * Wᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * (B * Bᴴ) * B := by rw [hW2]
        _ = (Bᴴ * B) * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.one_mul]
    · have hBU : B * (Bᴴ * W) = W := by
        calc B * (Bᴴ * W) = (B * Bᴴ) * W := by rw [Matrix.mul_assoc]
          _ = (W * Wᴴ) * W := by rw [hW2]
          _ = W * (Wᴴ * W) := by rw [Matrix.mul_assoc]
          _ = W := by rw [hW1, Matrix.mul_one]
      intro i
      rw [hBU]
      have h1 := hd i
      rw [ZetaAux.diag_eq] at h1
      exact_mod_cast h1.symm
  · rintro ⟨U, hU1, hU2, hd⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul]
      calc Uᴴ * Bᴴ * (B * U) = Uᴴ * (Bᴴ * B) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one, hU1]
    · rw [Matrix.conjTranspose_mul]
      calc B * U * (Uᴴ * Bᴴ) = B * (U * Uᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [hU2, Matrix.mul_one]
    · intro i
      rw [ZetaAux.diag_eq, ← hd i]
