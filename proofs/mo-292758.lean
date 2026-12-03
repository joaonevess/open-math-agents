import OMAStatements.S_mo_292758

namespace ZetaAux

open OMA.S_mo_292758 Matrix

theorem jj (K : Type) [Field K] : j K * j K = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [j, Matrix.mul_apply, Fin.sum_univ_two]

theorem jT (K : Type) [Field K] : (j K)ᵀ = -(j K) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [j]

theorem DD (K : Type) [Field K] (n : ℕ) :
    (diagonal fun _ : Fin n => j K) * (diagonal fun _ : Fin n => j K) = -1 := by
  rw [diagonal_mul_diagonal]
  ext a b : 2
  by_cases h : a = b
  · subst h
    simp [jj]
  · simp [h]

theorem DT (K : Type) [Field K] (n : ℕ) :
    (diagonal fun _ : Fin n => j K)ᵀ.map Matrix.transpose = -(diagonal fun _ : Fin n => j K) := by
  ext a b : 2
  by_cases h : a = b
  · subst h
    have h1 : ((diagonal fun _ : Fin n => j K)ᵀ.map Matrix.transpose) a a = (j K)ᵀ := by simp
    rw [h1, jT]
    simp
  · simp [h]

theorem transpose_comp {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K)) :
    (compRingEquiv (Fin n) (Fin 2) K A)ᵀ =
      compRingEquiv (Fin n) (Fin 2) K (Aᵀ.map Matrix.transpose) := by
  ext ⟨i, a⟩ ⟨k, b⟩
  rfl

theorem adj_eq {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K)) :
    quaternionAdjoint A = -((diagonal fun _ : Fin n => j K) * Aᵀ.map Matrix.transpose *
      (diagonal fun _ : Fin n => j K)) := by
  ext i k : 2
  simp [quaternionAdjoint, quaternionConj, diagonal_mul, mul_diagonal]

theorem main_thm (K : Type) [Field K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K)) :
    let e := compRingEquiv (Fin n) (Fin 2) K
    let J := symplecticForm K n
    J * J = -1 ∧ (∀ i, J i i = 0) ∧ Jᵀ = -J ∧
      (A * quaternionAdjoint A = 1 ↔ e A * J * (e A)ᵀ = J) := by
  intro e J
  have hDD := DD K n
  have hJ : J = e (diagonal fun _ : Fin n => j K) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ, ← map_mul, hDD, map_neg, map_one]
  · rintro ⟨i, a⟩
    rw [hJ]
    fin_cases a <;> simp [e, j]
  · rw [hJ, transpose_comp, DT, map_neg]
  · generalize hD : (diagonal fun _ : Fin n => j K) = D at hDD hJ
    have hconj : e A * J * (e A)ᵀ = e (A * D * Aᵀ.map Matrix.transpose) := by
      rw [transpose_comp, hJ, map_mul, map_mul]
    rw [hconj, hJ, e.injective.eq_iff, adj_eq, hD]
    constructor
    · intro h
      have h2 : A * (D * (Aᵀ.map Matrix.transpose * D)) = -1 := by
        have h' := h
        simp only [mul_assoc, mul_neg] at h'
        exact neg_eq_iff_eq_neg.mp h'
      have h3 := congrArg (fun Z => Z * D) h2
      simp only [mul_assoc, hDD, mul_neg, mul_one, neg_mul, one_mul, neg_inj] at h3
      simpa [mul_assoc] using h3
    · intro h
      calc A * -(D * Aᵀ.map Matrix.transpose * D)
          = -(A * D * Aᵀ.map Matrix.transpose * D) := by simp [mul_assoc]
        _ = -(D * D) := by rw [h]
        _ = 1 := by rw [hDD, neg_neg]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K _ n A
  exact ZetaAux.main_thm K n A
