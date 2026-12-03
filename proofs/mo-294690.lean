import OMAStatements.S_mo_294690

theorem OMA.solution : type_of% @OMA.S_mo_294690.main := by
  intro R _ I _
  apply existsUnique_congr
  intro J
  have hsurj : Function.Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk J) = J := Ideal.mk_ker
  have hJ : J = Ideal.comap (Ideal.Quotient.mk J) ⊥ := by
    rw [← RingHom.ker_eq_comap_bot, hker]
  constructor
  · rintro ⟨hI, hmax⟩
    have hne : Ideal.map (Ideal.Quotient.mk J) I ≠ ⊥ := by
      intro h
      apply hI
      rw [Ideal.map_eq_bot_iff_le_ker, hker] at h
      exact h
    have hess : ∀ L : Ideal (R ⧸ J), L ≠ ⊥ → Ideal.map (Ideal.Quotient.mk J) I ≤ L := by
      intro L hL
      have hlt : J < Ideal.comap (Ideal.Quotient.mk J) L := by
        refine lt_of_le_of_ne ?_ ?_
        · exact hJ.le.trans (Ideal.comap_mono bot_le)
        · intro heq
          apply hL
          have := Ideal.comap_injective_of_surjective _ hsurj (heq.symm.trans hJ)
          exact this
      have h1 := hmax _ hlt
      exact (Ideal.map_mono h1).trans (Ideal.map_comap_of_surjective _ hsurj L).le
    refine ⟨⟨hne, fun b hb => ?_⟩, fun L hL hdisj => ?_⟩
    · by_contra hb'
      exact absurd (hess b hb') (not_le_of_gt hb)
    · exact hne (hdisj.eq_bot_of_le (hess L hL))
  · rintro ⟨hat, hess⟩
    refine ⟨fun h => hat.1 ?_, fun K hlt => ?_⟩
    · rw [Ideal.map_eq_bot_iff_le_ker, hker]
      exact h
    · have hL : Ideal.map (Ideal.Quotient.mk J) K ≠ ⊥ := by
        intro h
        rw [Ideal.map_eq_bot_iff_le_ker, hker] at h
        exact hlt.not_ge h
      have hnd := hess _ hL
      rw [disjoint_iff] at hnd
      have hle : Ideal.map (Ideal.Quotient.mk J) I ⊓ Ideal.map (Ideal.Quotient.mk J) K ≤
          Ideal.map (Ideal.Quotient.mk J) I := inf_le_left
      rcases hat.le_iff.1 hle with h | h
      · exact absurd h hnd
      · have h2 : Ideal.map (Ideal.Quotient.mk J) I ≤ Ideal.map (Ideal.Quotient.mk J) K :=
          inf_eq_left.1 h
        have h3 : I ≤ Ideal.comap (Ideal.Quotient.mk J) (Ideal.map (Ideal.Quotient.mk J) K) :=
          (Ideal.le_comap_map).trans (Ideal.comap_mono h2)
        rw [Ideal.comap_map_of_surjective _ hsurj, ← hJ, sup_eq_left.2 hlt.le] at h3
        exact h3
