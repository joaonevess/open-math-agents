import OMAStatements.S_mo_130670

open scoped NNReal Matrix
open OMA.S_mo_130670

theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  intro n β A B p E hEc hBA hBE _
  set v : Fin n → ℝ := (B - A) *ᵥ p with hv
  set g : Fin n × Fin n → ℝ := fun e => if e ∈ E then 2 * |A e.1 e.2 * p e.2| else 0 with hg
  have hterm : ∀ i j, |(B - A) i j * p j| ≤ g (i, j) := by
    intro i j
    by_cases hij : (i, j) ∈ E
    · have hΔ : |B i j - A i j| ≤ 2 * |A i j| := by
        have h := hBE (i, j) hij
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h0 | h0 | h0
        · rw [h0]
          rw [zero_sub, abs_neg]
          linarith [abs_nonneg (A i j)]
        · rw [h0]
          have : -A i j - A i j = -(2 * A i j) := by ring
          rw [this, abs_neg, abs_mul]
          norm_num
        · rw [h0]
          have : 2 * A i j - A i j = A i j := by ring
          rw [this]
          linarith [abs_nonneg (A i j)]
      simp only [hg, if_pos hij]
      calc |(B - A) i j * p j| = |B i j - A i j| * |p j| := by rw [Matrix.sub_apply, abs_mul]
        _ ≤ 2 * |A i j| * |p j| := by gcongr
        _ = 2 * |A i j * p j| := by rw [abs_mul]; ring
    · have := hBA (i, j) hij
      simp only [hg, if_neg hij]
      simp [Matrix.sub_apply, this]
  have hv_i : ∀ i, |v i| ≤ ∑ j, g (i, j) := by
    intro i
    simp only [hv, Matrix.mulVec, dotProduct]
    calc |∑ j, (B - A) i j * p j| ≤ ∑ j, |(B - A) i j * p j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, g (i, j) := Finset.sum_le_sum (fun j _ => hterm i j)
  have hsum : ∑ i, |v i| ≤ ∑ e : Fin n × Fin n, g e := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum (fun i _ => hv_i i)
  have hgE : ∑ e : Fin n × Fin n, g e = 2 * ∑ e ∈ E, |A e.1 e.2 * p e.2| := by
    simp only [hg]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have hnorm : ‖WithLp.toLp 2 v‖ ≤ ∑ i, |v i| := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
    calc ∑ i, ‖(WithLp.toLp 2 v) i‖ ^ 2 = ∑ i, |v i| ^ 2 := by simp
      _ ≤ (∑ i, |v i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
  have hlw : ∑ e ∈ E, |A e.1 e.2 * p e.2| ≤ (largestWeight A p β : ℝ) := by
    have h1 : ∑ e ∈ E, weight A p e ≤ largestWeight A p β := by
      unfold largestWeight
      exact Finset.le_sup (f := fun E => ∑ e ∈ E, weight A p e)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ E), hEc⟩)
    have h2 : ((∑ e ∈ E, weight A p e : ℝ≥0) : ℝ) ≤ (largestWeight A p β : ℝ) := by
      exact_mod_cast h1
    have h3 : ((∑ e ∈ E, weight A p e : ℝ≥0) : ℝ) = ∑ e ∈ E, |A e.1 e.2 * p e.2| := by
      rw [NNReal.coe_sum]
      rfl
    rw [← h3]
    exact h2
  have hmain : ‖WithLp.toLp 2 v‖ ≤ 2 * (largestWeight A p β : ℝ) := by linarith
  exact div_le_div_of_nonneg_right hmain (norm_nonneg _)

