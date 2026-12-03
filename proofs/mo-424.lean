import OMAStatements.S_mo_424

theorem OMA.solution : type_of% @OMA.S_mo_424.main := by
  intro G _ _ _ _ _ _ X _ _ _ _ _
  have hX : Finite X := by
    rcases isEmpty_or_nonempty X with hE | ⟨⟨a⟩⟩
    · exact Finite.of_subsingleton
    · have hopen : IsOpen ((MulAction.stabilizer G a : Subgroup G) : Set G) := by
        have hc : Continuous fun g : G => g • a := continuous_id.smul continuous_const
        have : ((MulAction.stabilizer G a : Subgroup G) : Set G) = (fun g : G => g • a) ⁻¹' {a} := by
          ext g; simp [MulAction.mem_stabilizer_iff]
        rw [this]
        exact hc.isOpen_preimage _ (isOpen_discrete _)
      have hfin : Finite (G ⧸ MulAction.stabilizer G a) :=
        Subgroup.quotient_finite_of_isOpen _ hopen
      have h1 : Finite (MulAction.orbit G a) :=
        Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G a).symm
      have h2 : MulAction.orbit G a = Set.univ := MulAction.orbit_eq_univ G a
      rw [h2] at h1
      exact Set.finite_univ_iff.mp (Set.finite_coe_iff.mp h1)
  exact ⟨hX, fun g a => Set.toFinite _⟩
