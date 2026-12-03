import OMAStatements.S_mo_257043

open OMA.S_mo_257043

theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs _ _ _ hxs hAx
  have hmem : ∀ i, i ∈ supp xs ↔ xs i ≠ 0 := by intro i; simp [supp]
  have hsupp : ∀ i, i ∉ supp xs → xs i = 0 := by
    intro i hi
    by_contra h
    exact hi ((hmem i).mpr h)
  have hkey : ∀ (v : Fin n → ℝ), (∀ i, i ∉ supp xs → v i = 0) →
      ∀ r, (A.mulVec v) r = ∑ i : supp xs, v i * cols A xs i r := by
    intro v hv r
    have h1 : ∑ j : Fin n, A r j * v j = ∑ j ∈ supp xs, A r j * v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [hv j hj, mul_zero]
    show ∑ j : Fin n, A r j * v j = _
    rw [h1, ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    simp [cols, mul_comm]
  refine ⟨fun hdep => ?_, fun hli => ?_⟩
  · rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i0, hi0⟩ := hdep
    let lam : Fin n → ℝ := fun i => if h : i ∈ supp xs then g ⟨i, h⟩ else 0
    have hlam0 : ∀ i, i ∉ supp xs → lam i = 0 := by
      intro i hi
      simp [lam, hi]
    have hlamg : ∀ i : supp xs, lam i = g i := by
      intro i
      simp [lam, i.2]
    have hAlam : A.mulVec lam = 0 := by
      funext r
      rw [hkey lam hlam0 r]
      have := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Pi.zero_apply, ← this]
      apply Finset.sum_congr rfl
      intro i _
      rw [hlamg]
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ supp xs, |lam i| / xs i := ⟨_, rfl⟩
    have hSnn : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (hxs i))
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (1 + S) := ⟨_, rfl⟩
    have htpos : 0 < t := by rw [ht]; positivity
    have hbound : ∀ i, 0 ≤ xs i + t * lam i := by
      intro i
      by_cases hi : i ∈ supp xs
      · have hxi : 0 < xs i := lt_of_le_of_ne (hxs i) (Ne.symm ((hmem i).mp hi))
        have h1 : |lam i| / xs i ≤ S := by
          rw [hS]
          exact Finset.single_le_sum (f := fun i => |lam i| / xs i)
            (fun i _ => div_nonneg (abs_nonneg _) (hxs i)) hi
        have h2 : |lam i| ≤ xs i * (1 + S) := by
          have : |lam i| = xs i * (|lam i| / xs i) := by field_simp
          nlinarith
        have h3 : t * |lam i| ≤ xs i := by
          rw [ht, one_div, inv_mul_le_iff₀ (by positivity)]
          linarith
        have h4 : -(t * lam i) ≤ t * |lam i| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) htpos.le
        linarith
      · rw [hsupp i hi, hlam0 i hi]
        simp
    refine ⟨fun i => xs i + t * lam i, hbound, ?_, ?_⟩
    · have : (fun i => xs i + t * lam i) = xs + t • lam := by
        funext i
        simp
      rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, hAlam, hAx]
      simp
    · intro heq
      have h1 := congrFun heq i0.1
      have h2 : t * lam i0.1 = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · exact hi0 (by rw [← hlamg]; exact h)
  · constructor
    · intro hu x hx hAxy
      rw [hu x hx hAxy]
    · intro hopt x hx hAxy
      have hd0 : dvec xs ⬝ᵥ xs = 0 := by
        unfold dotProduct
        apply Finset.sum_eq_zero
        intro i _
        by_cases h : xs i = 0 <;> simp [dvec, h]
      have hle := hopt x hx hAxy
      rw [hd0] at hle
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ dvec xs j * x j := by
        intro j _
        unfold dvec
        split_ifs <;> simp [hx j]
      have hzero : ∀ i, xs i = 0 → x i = 0 := by
        intro i hi
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
          (le_antisymm hle (Finset.sum_nonneg hnn)) i (Finset.mem_univ i)
        simpa [dvec, hi] using h0
      have hdiff : ∀ i, i ∉ supp xs → (x - xs) i = 0 := by
        intro i hi
        simp [hsupp i hi, hzero i (hsupp i hi)]
      have hAdiff : A.mulVec (x - xs) = 0 := by
        rw [Matrix.mulVec_sub, hAxy, hAx]
        simp
      rw [Fintype.linearIndependent_iff] at hli
      have hz := hli (fun i => (x - xs) i) (by
        funext r
        have := hkey (x - xs) hdiff r
        rw [hAdiff] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← this]
        simp)
      funext i
      by_cases hi : i ∈ supp xs
      · have := hz ⟨i, hi⟩
        simp at this
        linarith
      · have := hdiff i hi
        simp at this
        linarith
