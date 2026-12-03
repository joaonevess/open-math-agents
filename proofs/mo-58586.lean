import OMAStatements.S_mo_58586

namespace ZetaAux

open OMA.S_mo_58586 Matrix

lemma resid_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (hM : ∀ i j, j ∉ neighbors i → M i j = 0) (S : Finset (Fin n)) (z : Fin n → ℝ)
    (hz : ∀ j ∉ S, z j = 0) (i : Fin n) :
    (M *ᵥ z) i + q i = rowResidual M q S (fun j : S => z j.val) i := by
  unfold rowResidual
  have h1 : ∑ j : S, (if j.val ∈ neighbors i then M i j.val * z j.val else 0)
      = ∑ j : S, M i j.val * z j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ∈ neighbors i
    · simp [h]
    · simp [h, hM i j.val h]
  rw [h1, Finset.sum_coe_sort S (fun j => M i j * z j), add_comm]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  exact (Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hz j hj])).symm

end ZetaAux

open Matrix OMA.S_mo_58586 in
theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  intro n M q hM
  constructor
  · rintro ⟨z, hz0, hw, hc⟩
    have hterm : ∀ i, z i * ((M *ᵥ z) i + q i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hz0 i) (hw i))).mp hc
      exact fun i => this i (Finset.mem_univ i)
    refine ⟨Finset.univ.filter (fun i => z i ≠ 0), fun j => z j.val, fun j => hz0 _, ?_, ?_⟩
    · intro i hi
      rw [← ZetaAux.resid_eq M q hM _ z (by intro j hj; simpa using hj)]
      have := hterm i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (mul_eq_zero.mp this).resolve_left hi
    · intro i _
      rw [← ZetaAux.resid_eq M q hM _ z (by intro j hj; simpa using hj)]
      exact hw i
  · rintro ⟨S, x, hx0, hS, hnS⟩
    classical
    let z : Fin n → ℝ := fun j => if h : j ∈ S then x ⟨j, h⟩ else 0
    have hzS : ∀ j ∉ S, z j = 0 := fun j hj => by simp [z, hj]
    have hxz : (fun j : S => z j.val) = x := by
      funext j; simp [z, j.2]
    have hres : ∀ i, (M *ᵥ z) i + q i = rowResidual M q S x i := by
      intro i
      rw [ZetaAux.resid_eq M q hM S z hzS i, hxz]
    refine ⟨z, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j ∈ S
      · simp [z, h, hx0]
      · simp [z, h]
    · intro i
      rw [hres]
      by_cases h : i ∈ S
      · rw [hS i h]
      · exact hnS i h
    · apply Finset.sum_eq_zero
      intro i _
      show z i * ((M *ᵥ z) i + q i) = 0
      rw [hres]
      by_cases h : i ∈ S
      · rw [hS i h]; simp
      · rw [hzS i h]; simp
