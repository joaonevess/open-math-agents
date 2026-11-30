import OMAReductions.R_opg_fractional_hadwiger_R1

namespace A5FH

open OMA.S_opg_fractional_hadwiger

theorem chif_le_chi (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    chif G ≤ chi G := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  let cls : Fin (G.chromaticNumber.toNat) → Finset V :=
    fun i => Finset.univ.filter (fun v => C v = i)
  let T : Finset (Finset V) := Finset.univ.image cls
  let w : Finset V → ℝ := fun I => if I ∈ T then 1 else 0
  have hw0 : ∀ I, 0 ≤ w I := by
    intro I
    simp only [w]
    split_ifs <;> norm_num
  have hsum : ∑ I, w I = (T.card : ℝ) := by
    simp [w, Finset.sum_ite_mem]
  unfold chif chi
  apply csInf_le_of_le (b := ∑ I, w I)
  · refine ⟨0, ?_⟩
    rintro s ⟨w', hw', -, -, rfl⟩
    exact Finset.sum_nonneg (fun I _ => hw' I)
  · refine ⟨w, hw0, ?_, ?_, rfl⟩
    · intro I hI
      have hIT : I ∈ T := by
        by_contra hc
        exact hI (by simp [w, hc])
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hIT
      intro u hu v hv _ hadj
      simp only [cls, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hv
      exact C.valid hadj (hu.trans hv.symm)
    · intro v
      have hv : cls (C v) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
        simp [cls]
      have h1 : w (cls (C v)) = 1 := by
        simp only [w]
        rw [if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
      calc (1:ℝ) = w (cls (C v)) := h1.symm
        _ ≤ _ := Finset.single_le_sum (fun I _ => hw0 I) hv
  · rw [hsum]
    have : T.card ≤ G.chromaticNumber.toNat :=
      Finset.card_image_le.trans (by simp)
    exact_mod_cast this

end A5FH

theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1.H1 := by
  intro V _ _ G
  exact A5FH.chif_le_chi V G
