import OMAStatements.S_mo_291748

theorem OMA.solution : type_of% @OMA.S_mo_291748.main := by
  intro R _ I
  unfold OMA.S_mo_291748.StarProperty
  constructor
  · intro h
    have hI : ∃ x : R, I = Ideal.span {x} := by
      have h1 : I ≤ ⨆ r : I, Ideal.span {(r : R)} := by
        intro a ha
        exact Ideal.mem_iSup_of_mem (⟨a, ha⟩ : I) (Ideal.subset_span rfl)
      obtain ⟨r, hr⟩ := h (fun r : I => Ideal.span {(r : R)}) h1
      refine ⟨r, le_antisymm hr ?_⟩
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact r.2
    obtain ⟨x, rfl⟩ := hI
    have hx0 : x ≠ 0 := by
      rintro rfl
      have h1 : Ideal.span {(0 : R)} ≤ ⨆ i : PEmpty, (⊥ : Ideal R) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact zero_mem _
      obtain ⟨i, _⟩ := h (fun _ : PEmpty => (⊥ : Ideal R)) h1
      exact i.elim
    refine ⟨x, rfl, { carrier := {a | ¬ a ∣ x}
                      zero_mem' := ?_
                      add_mem' := ?_
                      smul_mem' := ?_ }, rfl, ?_⟩
    · intro a b ha hb hab
      have hle : Ideal.span {x} ≤ ⨆ i : ULift Bool,
          (if i.down then Ideal.span {a} else Ideal.span {b}) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        obtain ⟨c, hc⟩ := hab
        rw [hc]
        refine Ideal.mul_mem_right c _ (add_mem ?_ ?_)
        · exact Ideal.mem_iSup_of_mem (ULift.up true) (by simpa using Ideal.subset_span rfl)
        · exact Ideal.mem_iSup_of_mem (ULift.up false) (by simpa using Ideal.subset_span rfl)
      obtain ⟨⟨i⟩, hi⟩ := h (fun i : ULift Bool =>
        if i.down then Ideal.span {a} else Ideal.span {b}) hle
      have hxi := hi (Ideal.subset_span rfl)
      cases i
      · simp [Ideal.mem_span_singleton] at hxi
        exact hb hxi
      · simp [Ideal.mem_span_singleton] at hxi
        exact ha hxi
    · intro h0
      exact hx0 (zero_dvd_iff.mp h0)
    · intro c a ha hca
      exact ha (dvd_of_mul_left_dvd hca)
    · intro htop
      rw [Ideal.eq_top_iff_one] at htop
      exact htop (one_dvd x)
  · rintro ⟨x, rfl, M, hM, -⟩
    intro A J hle
    by_contra hall
    have hall' : ∀ i, ¬ Ideal.span {x} ≤ J i := fun i hi => hall ⟨i, hi⟩
    have hJM : ∀ i, J i ≤ M := by
      intro i a ha
      have hmem : a ∈ (M : Set R) ↔ a ∈ {a | ¬ a ∣ x} := by rw [hM]
      rw [SetLike.mem_coe] at hmem
      rw [hmem]
      intro hdvd
      apply hall' i
      rw [Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact Ideal.mul_mem_right c _ ha
    have hxM : x ∈ M := iSup_le hJM (hle (Ideal.subset_span rfl))
    have hx : x ∈ (M : Set R) := hxM
    rw [hM] at hx
    exact hx (dvd_refl x)
