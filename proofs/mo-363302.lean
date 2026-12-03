import OMAStatements.S_mo_363302

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K hK P hP e h0 hpow hdecomp K1 hK1 hKK1 g hg
  obtain ⟨⟨k, v⟩, hgv⟩ := hdecomp g
  simp only at hgv
  have hq : ((e v : P) : G) ∈ K1 := by
    have : ((e v : P) : G) = (k : G)⁻¹ * g := by rw [hgv]; group
    rw [this]
    exact K1.mul_mem (K1.inv_mem (hKK1 k.2)) hg
  have hD : IsCompact (Subtype.val ⁻¹' (K1 : Set G) : Set P) :=
    hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK1
  have hC : IsCompact (e ⁻¹' (Subtype.val ⁻¹' (K1 : Set G) : Set P) : Set V) :=
    e.isCompact_preimage.mpr hD
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le).mp hC.isBounded
  have hv : v = 0 := by
    by_contra hv0
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖v‖)
    have hmem : (m • v) ∈ (e ⁻¹' (Subtype.val ⁻¹' (K1 : Set G) : Set P) : Set V) := by
      show ((e (m • v) : P) : G) ∈ K1
      rw [hpow]
      exact K1.pow_mem hq m
    have h1 := hR _ hmem
    have hn : ‖m • v‖ = (m : ℝ) * ‖v‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
      simp
    rw [hn] at h1
    rw [div_lt_iff₀ hpos] at hm
    linarith
  subst hv
  rw [h0, mul_one] at hgv
  rw [hgv]
  exact k.2
