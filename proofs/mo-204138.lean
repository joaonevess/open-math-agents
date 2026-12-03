import OMAStatements.S_mo_204138

namespace ZetaAux

open Polynomial

lemma M_gt_one {ε : ℝ} (h1 : 1 / 2 ≤ ε) (h2 : ε < 1) : 1 < OMA.S_mo_204138.M ε := by
  unfold OMA.S_mo_204138.M
  have hs : 0 < 3 * ε - 1 := by linarith
  have : 1 < (1 + ε) / (3 * ε - 1) := by
    rw [lt_div_iff₀ hs]; linarith
  nlinarith

lemma quad_bound {ε : ℝ} (h1 : 1 / 2 ≤ ε) (h2 : ε < 1) :
    (1 - ε) * (1 + OMA.S_mo_204138.M ε) ^ 2 ≤ 4 * (1 + ε) * OMA.S_mo_204138.M ε := by
  have hs : 0 < 3 * ε - 1 := by linarith
  have hM : OMA.S_mo_204138.M ε * (3 * ε - 1) ^ 2 = (1 + ε) ^ 2 := by
    unfold OMA.S_mo_204138.M
    rw [div_pow]
    exact div_mul_cancel₀ _ (pow_pos hs 2).ne'
  generalize OMA.S_mo_204138.M ε = M at hM ⊢
  have hs4 : 0 < (3 * ε - 1) ^ 4 := by positivity
  refine le_of_mul_le_mul_right ?_ hs4
  have e1 : (1 - ε) * (1 + M) ^ 2 * (3 * ε - 1) ^ 4
      = (1 - ε) * ((3 * ε - 1) ^ 2 + (1 + ε) ^ 2) ^ 2 := by
    rw [← hM]; ring
  have e2 : 4 * (1 + ε) * M * (3 * ε - 1) ^ 4 = 4 * (1 + ε) * (1 + ε) ^ 2 * (3 * ε - 1) ^ 2 := by
    rw [← hM]; ring
  rw [e1, e2]
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ ε = t + 1 / 2 := ⟨ε - 1 / 2, by linarith, by ring⟩
  have e : 4 * (1 + (t + 1 / 2)) * (1 + (t + 1 / 2)) ^ 2 * (3 * (t + 1 / 2) - 1) ^ 2
      - (1 - (t + 1 / 2)) * ((3 * (t + 1 / 2) - 1) ^ 2 + (1 + (t + 1 / 2)) ^ 2) ^ 2
      = 4 * (34 * t ^ 5 + 61 * t ^ 4 + 81 * t ^ 3 + 97 / 2 * t ^ 2 + 77 / 8 * t + 1 / 16) := by
    ring
  have : 0 ≤ 4 * (34 * t ^ 5 + 61 * t ^ 4 + 81 * t ^ 3 + 97 / 2 * t ^ 2 + 77 / 8 * t + 1 / 16) := by
    positivity
  linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_204138.main := by
  intro ε h1 h2
  have hM := ZetaAux.M_gt_one h1 h2
  constructor
  · intro n S0 S1 f hu hi h0 h1' hne
    classical
    let T : Finset ℝ := (Finset.univ.filter (fun v => v ∈ S1)).image (OMA.S_mo_204138.evalVertex f)
    have hmemT : ∀ v ∈ S1, OMA.S_mo_204138.evalVertex f v ∈ T := by
      intro v hv
      exact Finset.mem_image_of_mem _ (by simpa using hv)
    have hTpos : ∀ y ∈ T, 0 < y := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have := (h1' v (by simpa using hv)).1
      linarith
    let q : Polynomial ℝ := ∏ y ∈ T, (1 - Polynomial.C y⁻¹ * Polynomial.X)
    have hδ : 0 < 1 - 1 / OMA.S_mo_204138.M ε := by
      have : 1 / OMA.S_mo_204138.M ε < 1 := (div_lt_one (by linarith)).mpr hM
      linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ h2
    refine ⟨N + T.card, 1 - q, ?_, ?_, ?_, ?_, ?_⟩
    · calc ε ^ (2 * (N + T.card)) ≤ ε ^ N :=
            pow_le_pow_of_le_one (by linarith) h2.le (by omega)
        _ < _ := hN
    · have hq : q.natDegree ≤ T.card := by
        have h5 := Polynomial.natDegree_prod_le T
          (fun y : ℝ => 1 - Polynomial.C y⁻¹ * Polynomial.X)
        have h6 := Finset.sum_le_card_nsmul T
          (fun y : ℝ => (1 - Polynomial.C y⁻¹ * Polynomial.X).natDegree) 1
          (fun y _ => by
            show (1 - Polynomial.C y⁻¹ * Polynomial.X).natDegree ≤ 1
            compute_degree)
        have h7 := h5.trans h6
        simpa using h7
      have h3 : (1 - q).natDegree ≤ max (Polynomial.natDegree (1 : Polynomial ℝ)) q.natDegree :=
        Polynomial.natDegree_sub_le _ _
      rw [Polynomial.natDegree_one] at h3
      have h4 : max 0 q.natDegree = q.natDegree := by simp
      omega
    · simp [q, Polynomial.eval_prod]
    · intro v hv
      rw [h0 v hv]
      simp [q, Polynomial.eval_prod]
    · intro v hv
      have hy := hmemT v hv
      have hyne : OMA.S_mo_204138.evalVertex f v ≠ 0 := (hTpos _ hy).ne'
      have hq0 : q.eval (OMA.S_mo_204138.evalVertex f v) = 0 := by
        simp only [q, Polynomial.eval_prod]
        refine Finset.prod_eq_zero hy ?_
        simp [hyne]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, hq0, sub_zero]
      exact ⟨le_refl _, hM.le⟩
  · intro n S0 S1 f hu hi h0 h1'
    have hq := ZetaAux.quad_bound h1 h2
    generalize hMdef : OMA.S_mo_204138.M ε = M at hM hq h1' ⊢
    have hx0 : 0 < (1 + M) / 2 := by linarith
    obtain ⟨x0, hx0def⟩ : ∃ x0 : ℝ, x0 = (1 + M) / 2 := ⟨_, rfl⟩
    rw [← hx0def] at hx0
    obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (1 + ε) / x0 ^ 2 := ⟨_, rfl⟩
    have hβ : β * x0 ^ 2 = 1 + ε := by
      rw [hβdef]; field_simp
    have hβpos : 0 < β := by
      rw [hβdef]; apply div_pos (by linarith) (by positivity)
    refine ⟨Polynomial.C (2 * β * x0) * Polynomial.X - Polynomial.C β * Polynomial.X ^ 2,
      ?_, ?_, ?_, ?_⟩
    · compute_degree
    · simp
    · intro v hv
      rw [h0 v hv]
      simp
    · intro v hv
      obtain ⟨hy1, hy2⟩ := h1' v hv
      generalize OMA.S_mo_204138.evalVertex f v = y at hy1 hy2 ⊢
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      have hx0sq : x0 ^ 2 = (1 + M) ^ 2 / 4 := by rw [hx0def]; ring
      have hlow : 1 - ε ≤ β * M := by
        have hx2 : 0 < x0 ^ 2 := by positivity
        refine le_of_mul_le_mul_right ?_ hx2
        have : β * M * x0 ^ 2 = M * (β * x0 ^ 2) := by ring
        rw [this, hβ, hx0sq]
        linarith [hq]
      constructor
      · have e : 2 * β * x0 * y - β * y ^ 2 = β * M + β * ((y - 1) * (M - y)) := by
          have : 2 * x0 = 1 + M := by rw [hx0def]; ring
          calc 2 * β * x0 * y - β * y ^ 2 = β * (2 * x0) * y - β * y ^ 2 := by ring
            _ = β * (1 + M) * y - β * y ^ 2 := by rw [this]
            _ = β * M + β * ((y - 1) * (M - y)) := by ring
        have : 0 ≤ β * ((y - 1) * (M - y)) :=
          mul_nonneg hβpos.le (mul_nonneg (by linarith) (by linarith))
        rw [e]
        linarith
      · have e : 2 * β * x0 * y - β * y ^ 2 = β * x0 ^ 2 - β * (y - x0) ^ 2 := by ring
        have : 0 ≤ β * (y - x0) ^ 2 := mul_nonneg hβpos.le (sq_nonneg _)
        rw [e, hβ]
        linarith
