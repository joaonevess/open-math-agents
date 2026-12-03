import OMAStatements.S_mo_118239

open OMA.S_mo_118239

theorem ZetaAux.card_interval (p t : ℕ) [Fact p.Prime] (h2 : t < p) :
    (interval p t).card = t := by
  rw [interval, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem ZetaAux.zero_notMem (p t : ℕ) [Fact p.Prime] (h2 : t < p) :
    (0 : ZMod p) ∉ interval p t := by
  intro h
  simp only [interval, Finset.mem_image, Finset.mem_Icc] at h
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := h
  have := (ZMod.natCast_eq_zero_iff a p).1 ha
  have := Nat.le_of_dvd (by omega) this
  omega

theorem ZetaAux.main (p t : ℕ) [Fact p.Prime] (h1 : 1 ≤ t) (h2 : t < p) :
    max 1 (2 * t - (p - 1)) ≤ (inversePairs p t).card := by
  classical
  set S := interval p t with hS
  have hcardS : S.card = t := ZetaAux.card_interval p t h2
  have h0S : (0 : ZMod p) ∉ S := ZetaAux.zero_notMem p t h2
  set T := S.image (fun a => a⁻¹) with hT
  have hcardT : T.card = t := by
    rw [hT, Finset.card_image_of_injective _ inv_injective, hcardS]
  have h0T : (0 : ZMod p) ∉ T := by
    intro h
    simp only [hT, Finset.mem_image] at h
    obtain ⟨b, hb, hb0⟩ := h
    rw [inv_eq_zero] at hb0
    exact h0S (hb0 ▸ hb)
  have hinter : inversePairs p t = S ∩ T := by
    ext a
    simp only [inversePairs, Finset.mem_filter, Finset.mem_inter, hT, Finset.mem_image]
    constructor
    · rintro ⟨ha, ha'⟩
      exact ⟨ha, a⁻¹, ha', inv_inv a⟩
    · rintro ⟨ha, b, hb, hba⟩
      refine ⟨ha, ?_⟩
      rw [← hba, inv_inv]
      exact hb
  have hunion : (S ∪ T).card ≤ p - 1 := by
    have hsub : S ∪ T ⊆ Finset.univ.erase (0 : ZMod p) := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.1 hx with h | h
      · exact h0S h
      · exact h0T h
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
  have hsum := Finset.card_union_add_card_inter S T
  have h1mem : (1 : ZMod p) ∈ S ∩ T := by
    rw [Finset.mem_inter]
    have h1S : (1 : ZMod p) ∈ S := by
      simp only [hS, interval, Finset.mem_image, Finset.mem_Icc]
      exact ⟨1, ⟨le_refl 1, h1⟩, by simp⟩
    refine ⟨h1S, ?_⟩
    simp only [hT, Finset.mem_image]
    exact ⟨1, h1S, by simp⟩
  rw [hinter]
  refine max_le ?_ ?_
  · exact Finset.card_pos.2 ⟨1, h1mem⟩
  · omega

theorem OMA.solution : type_of% @OMA.S_mo_118239.main := by
  intro p t _ h1 h2
  exact ZetaAux.main p t h1 h2
