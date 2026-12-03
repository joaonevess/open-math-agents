import OMAStatements.S_mo_352808

namespace ZetaAux352808

open OMA.S_mo_352808 Finset

def Sg (m : ℕ) : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun k j => if j ≤ k then 1 else 0

def Dm (m : ℕ) (h : ℕ → ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun j t => if j ≤ t then (h (t.val - j.val) : ℚ) else 0

theorem cartan_eq (m : ℕ) (h : ℕ → ℕ) : cartan m h = Sg m * Dm m h := by
  ext k t
  have hk := k.2
  have ht := t.2
  have A : (Sg m * Dm m h) k t =
      ∑ j ∈ range m, if j ≤ k.val ∧ j ≤ t.val then (h (t.val - j) : ℚ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j ≤ k.val ∧ j ≤ t.val then (h (t.val - j) : ℚ) else 0) m]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Sg, Dm, Matrix.of_apply, Fin.le_def]
    split_ifs <;> simp_all
  have B : (∑ j ∈ range m, if j ≤ k.val ∧ j ≤ t.val then (h (t.val - j) : ℚ) else 0) =
      ∑ j ∈ range (min k.val t.val + 1), (h (t.val - j) : ℚ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have C : (∑ j ∈ range (min k.val t.val + 1), (h (t.val - j) : ℚ)) =
      ∑ i ∈ Ico (t.val - k.val) (t.val + 1), (h i : ℚ) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_reflect (fun i => (h i : ℚ)) 0 (by omega : min k.val t.val + 1 ≤ t.val + 1)]
    have : t.val + 1 - (min k.val t.val + 1) = t.val - k.val := by omega
    rw [this]
    simp
  rw [A, B, C]
  rfl

theorem det_Sg (m : ℕ) : (Sg m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Sg]
  · intro i j hij
    simp only [Sg, Matrix.of_apply]
    rw [if_neg]
    simpa using hij

theorem det_Dm (m : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 1) : (Dm m h).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Dm, h0]
  · intro i j hij
    simp only [Dm, Matrix.of_apply]
    rw [if_neg]
    simpa using hij

end ZetaAux352808

theorem OMA.solution : type_of% @OMA.S_mo_352808.main := by
  intro m hm h h0
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hdet : IsUnit (OMA.S_mo_352808.cartan (m' + 1) h).det := by
    rw [ZetaAux352808.cartan_eq, Matrix.det_mul, ZetaAux352808.det_Sg, ZetaAux352808.det_Dm _ _ h0]
    simp
  have hcol : ∀ k : Fin (m' + 1), OMA.S_mo_352808.cartan (m' + 1) h k 0 = 1 := by
    intro k
    simp [OMA.S_mo_352808.cartan, h0]
  have hinv := Matrix.nonsing_inv_mul _ hdet
  have hrow : ∀ k : Fin (m' + 1), ∑ t, (OMA.S_mo_352808.cartan (m' + 1) h)⁻¹ k t = if k = 0 then 1 else 0 := by
    intro k
    have := congrFun (congrFun hinv k) 0
    rw [Matrix.mul_apply] at this
    simp only [hcol, mul_one] at this
    rw [this]
    simp [Matrix.one_apply]
  unfold OMA.S_mo_352808.magnitude
  simp [hrow]
