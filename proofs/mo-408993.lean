import OMAStatements.S_mo_408993

namespace ZetaAux
open OMA.S_mo_408993

theorem key (T : ℕ) (hT : 0 < T) : (T : ℝ) ≤ totalMass T := by
  have hT2 : (0 : ℤ) < T := by exact_mod_cast hT
  have hsub : (Finset.Icc (2 * (T : ℤ)) (3 * (T : ℤ))) ×ˢ (Finset.Icc (0 : ℤ) (T : ℤ)) ⊆
      latticeAtoms T := by
    intro z hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    simp only [latticeAtoms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by nlinarith, by nlinarith⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hc
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  unfold totalMass
  rw [le_div_iff₀ hT']
  have e1 : (3 * (T : ℤ) + 1 - 2 * T).toNat = T + 1 := by omega
  have e2 : ((T : ℤ) + 1 - 0).toNat = T + 1 := by omega
  rw [e1, e2] at hc
  have : T * T ≤ (latticeAtoms T).card := le_trans (by nlinarith) hc
  exact_mod_cast this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h := ZetaAux.key (n + 1) (Nat.succ_pos n)
  have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact le_trans this h
