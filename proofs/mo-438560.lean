import OMAStatements.S_mo_438560

theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp U hU
    have := Fact.mk hp
    obtain ⟨a, haU, ha0⟩ := hU 0 1
    obtain ⟨b, hbU, hb1⟩ := hU 1 1
    by_cases h1 : a 1 = 0
    · by_cases h2 : b 0 = 0
      · refine ⟨a + b, U.add_mem haU hbU, ?_⟩
        intro i; fin_cases i <;> simp [ha0, hb1, h1, h2]
      · refine ⟨b, hbU, ?_⟩
        intro i; fin_cases i <;> simp [h2, hb1]
    · refine ⟨a, haU, ?_⟩
      intro i; fin_cases i <;> simp [ha0, h1]
  · intro p hp n U hrank hU
    have := Fact.mk hp
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hrank
    refine ⟨v.1, v.2, fun i h0 => ?_⟩
    obtain ⟨x, hxU, hx⟩ := hU i 1
    obtain ⟨c, hc⟩ := hv ⟨x, hxU⟩
    have h : x i = c * v.1 i := by
      have := congrArg (fun w : U => w.1 i) hc
      simpa using this.symm
    rw [h0, mul_zero] at h
    exact one_ne_zero (hx.symm.trans h)
  · have h1 : ![(1 : ZMod 2), 1, 0] ∈ Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0], ![0, 1, 1]} :=
      Submodule.subset_span (by simp)
    have h2 : ![(0 : ZMod 2), 1, 1] ∈ Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0], ![0, 1, 1]} :=
      Submodule.subset_span (by simp)
    constructor
    · intro i c
      fin_cases i
      · exact ⟨c • ![1, 1, 0], Submodule.smul_mem _ _ h1, by simp⟩
      · exact ⟨c • ![1, 1, 0], Submodule.smul_mem _ _ h1, by simp⟩
      · exact ⟨c • ![0, 1, 1], Submodule.smul_mem _ _ h2, by simp⟩
    · intro x hx hfs
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      have e0 := hfs 0
      have e1 := hfs 1
      have e2 := hfs 2
      simp at e0 e1 e2
      clear hfs hx
      revert e0 e1 e2
      revert a b
      decide +kernel
