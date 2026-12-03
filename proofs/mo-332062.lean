import OMAStatements.S_mo_332062

open OMA.S_mo_332062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  intro hmain
  obtain ⟨C, hC, h⟩ := hmain
  let p : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 0 (1:ℝ)
  let b : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 0 (1:ℝ)
  have hpi : ∀ i, p i = (Pi.single 0 (1:ℝ) : ℕ → ℝ) i := fun i => by
    simp [p, lp.single_apply]
  have hbi : ∀ i, b i = (Pi.single 0 (1:ℝ) : ℕ → ℝ) i := fun i => by
    simp [b, lp.single_apply]
  have hnp : ‖p‖ = 1 := by
    simp [p, lp.norm_single]
  have hnb : ‖b‖ = 1 := by
    simp [b, lp.norm_single]
  have hp0 : p 0 = 1 := by simp [hpi]
  have hpne : ∀ i, i ≠ 0 → p i = 0 := fun i hi => by simp [hpi, hi]
  have hanti : Antitone p := by
    intro i j hij
    show p j ≤ p i
    by_cases hj : j = 0
    · have : i = 0 := by omega
      subst this; subst hj; exact le_refl _
    · rw [hpne j hj]
      by_cases hi : i = 0
      · rw [hi, hp0]; norm_num
      · rw [hpne i hi]
  have hnn : ∀ i, 0 ≤ p i := fun i => by
    by_cases hi : i = 0
    · rw [hi, hp0]; norm_num
    · rw [hpne i hi]
  -- phi vanishes
  have hphi : phi p (1/2) = 0 := by
    unfold phi
    rw [Finset.sum_eq_zero, Real.zero_rpow (by norm_num)]
    intro i hi
    have : i ≠ 0 := by
      have := (Finset.mem_Ico.mp hi).1
      omega
    rw [hpne i this, Real.zero_rpow (by norm_num)]
  have hK1 : 1 ≤ kFunctional p 1 := by
    unfold kFunctional
    apply le_csInf
    · exact ⟨_, 0, b, fun i => by simp [hbi, hpi], rfl⟩
    · rintro v ⟨a, b', hab, rfl⟩
      have h1 : ‖a 0‖ ≤ ‖a‖ := lp.norm_apply_le_norm (by norm_num) a 0
      have h2 : ‖b' 0‖ ≤ ‖b'‖ := lp.norm_apply_le_norm (by norm_num) b' 0
      have h3 := hab 0
      rw [hp0] at h3
      have h4 : (1:ℝ) ≤ ‖a 0‖ + ‖b' 0‖ := by
        calc (1:ℝ) = ‖a 0 + b' 0‖ := by rw [h3]; simp
          _ ≤ ‖a 0‖ + ‖b' 0‖ := norm_add_le _ _
      linarith
  have hKle : ∀ t : ℝ, 0 ≤ t → kFunctional p t ≤ t := by
    intro t ht
    unfold kFunctional
    refine le_trans (csInf_le (a := ‖(0 : lp (fun _ : ℕ => ℝ) 1)‖ + t * ‖b‖) ?_ ?_) ?_
    · refine ⟨0, ?_⟩
      rintro v ⟨a, b', _, rfl⟩
      positivity
    · exact ⟨0, b, fun i => by simp [hbi, hpi], rfl⟩
    · simp [hnb]
  have hpsi : 1/2 ≤ psi p (1/2) := by
    unfold psi
    apply le_csInf
    · exact ⟨1, by norm_num, by linarith⟩
    · rintro t ⟨ht0, ht⟩
      have := hKle t ht0
      linarith
  have hfin := h p (1/2) hnn hanti hnp (by norm_num) (by norm_num)
  rw [hphi] at hfin
  simp at hfin
  linarith
