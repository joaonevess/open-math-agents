import OMAStatements.S_mo_347709

theorem OMA.solution : type_of% @OMA.S_mo_347709.main := by
  intro p G _ _ _ A _ _ s hs
  have hs' : ∀ q, ((s q : G) : G ⧸ A) = q := fun q => hs q
  constructor
  · rintro ⟨H, hH⟩
    have hd := hH.disjoint
    -- the unique element of H over q
    have hex : ∀ q : G ⧸ A, ∃ h : G, h ∈ H ∧ (h : G ⧸ A) = q := by
      intro q
      obtain ⟨⟨a, h⟩, hah⟩ := hH.2 (s q)
      refine ⟨h.1, h.2, ?_⟩
      have : (a.1 * h.1 : G) = s q := hah
      have ha : (a.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
      rw [← hs' q, ← this, QuotientGroup.mk_mul, ha, one_mul]
    choose t htH htq using hex
    have hmul : ∀ x y, t x * t y = t (x * y) := by
      intro x y
      have hm : (t x * t y)⁻¹ * t (x * y) ∈ H :=
        H.mul_mem (H.inv_mem (H.mul_mem (htH x) (htH y))) (htH _)
      have hA : (t x * t y)⁻¹ * t (x * y) ∈ A := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.mk_mul, htq, htq, htq]
        simp
      have h1 : (t x * t y)⁻¹ * t (x * y) = 1 := by
        have := Subgroup.disjoint_def.mp hd hA hm
        exact this
      exact inv_mul_eq_one.mp h1
    have huA : ∀ q, t q * (s q)⁻¹ ∈ A := by
      intro q
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, htq, hs']
      simp
    refine ⟨fun q => ⟨t q * (s q)⁻¹, huA q⟩, ?_⟩
    intro x y
    show (t x * (s x)⁻¹) * (s x * (t y * (s y)⁻¹) * (s x)⁻¹) * (s x * s y * (s (x * y))⁻¹) =
      t (x * y) * (s (x * y))⁻¹
    rw [← hmul x y]
    group
  · rintro ⟨u, hu⟩
    have ht : ∀ x y, ((u x : G) * s x) * ((u y : G) * s y) = (u (x * y) : G) * s (x * y) := by
      intro x y
      rw [← hu x y]
      group
    let φ : (G ⧸ A) →* G := MonoidHom.mk' (fun q => (u q : G) * s q) (fun a b => (ht a b).symm)
    refine ⟨φ.range, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
    · rw [Subgroup.disjoint_def]
      intro g hgA hgH
      obtain ⟨q, rfl⟩ := hgH
      have hq : q = 1 := by
        have h1 : ((φ q : G) : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr hgA
        have h2 : ((φ q : G) : G ⧸ A) = q := by
          show (((u q : G) * s q : G) : G ⧸ A) = q
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (u q).2, one_mul, hs']
        rw [← h2, h1]
      rw [hq, map_one]
    · apply Set.eq_univ_of_forall
      intro g
      refine ⟨g * (φ (g : G ⧸ A))⁻¹, ?_, φ (g : G ⧸ A), ⟨_, rfl⟩, by group⟩
      rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      have h2 : ((φ (g : G ⧸ A) : G) : G ⧸ A) = (g : G ⧸ A) := by
        show (((u (g : G ⧸ A) : G) * s (g : G ⧸ A) : G) : G ⧸ A) = (g : G ⧸ A)
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (u _).2, one_mul, hs']
      rw [h2]
      simp
