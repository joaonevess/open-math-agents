import OMAStatements.S_mo_416702

namespace ZetaAux

open OMA.S_mo_416702

lemma threshold_nonneg (b : ProjectiveLine → ℝ) : 0 ≤ threshold b :=
  Real.sSup_nonneg (fun _ ht => ht.1)

lemma threshold_le (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : 0 < m) :
    threshold (boundary c m (Polynomial.X ^ m)) ≤ 1 / (m + c) := by
  unfold threshold
  have hpos : (0 : ℝ) < m + c := by positivity
  apply Real.sSup_le
  · rintro t ⟨ht0, ht⟩
    have h := ht (some 0)
    have hb : boundary c m (Polynomial.X ^ m) (some 0) = m + c := by
      have hr : Polynomial.rootMultiplicity (0 : ℂ) (Polynomial.X ^ m) = m := by
        have := Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) m
        simpa using this
      simp [boundary, sectionDivisor, hr]
    rw [hb] at h
    rw [le_div_iff₀ hpos]
    exact h
  · positivity

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  have h0 := h (1/2) (by norm_num) (by norm_num)
  set S := OMA.S_mo_416702.thresholds (1/2) with hS
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t ⟨m, s, _, _, _, rfl⟩
    exact ZetaAux.threshold_nonneg _
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / sInf S)
  have hm0 : 0 < m := by
    have : (0:ℝ) < 1 / sInf S := by positivity
    exact_mod_cast this.trans hm
  have hmem : OMA.S_mo_416702.threshold (OMA.S_mo_416702.boundary (1/2) m (Polynomial.X ^ m)) ∈ S := by
    refine ⟨m, Polynomial.X ^ m, hm0, ?_, ?_, rfl⟩
    · exact pow_ne_zero _ Polynomial.X_ne_zero
    · simp
  have h1 := (csInf_le hbdd hmem).trans (ZetaAux.threshold_le (1/2) (by norm_num) m hm0)
  have h2 : 1 / (m + 1/2 : ℝ) < sInf S := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ h0).mp hm
    nlinarith
  linarith
