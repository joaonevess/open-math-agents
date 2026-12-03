import OMAStatements.S_mo_402775

open OMA.S_mo_402775

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have hle : ∀ H : Subgroup G, preserves S H → H ≤ (setStabilizer S : Subgroup G) := by
      intro H hH g hg x
      refine ⟨fun h => ?_, fun h => hH g hg x h⟩
      have := hH g⁻¹ (H.inv_mem hg) (g • x) h
      simpa using this
    refine ⟨?_, hle, ?_⟩
    · intro g hg x hx
      exact (hg x).2 hx
    · constructor
      · rintro ⟨H, hP, hC⟩ x hx y hy
        obtain ⟨g, hg, hgx⟩ := hC x hx y hy
        exact ⟨g, hle H hP hg, hgx⟩
      · intro hC
        exact ⟨setStabilizer S, fun g hg x hx => (hg x).2 hx, hC⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      have hx' : f x = b := hx
      have hg' : g • b = b := hg
      show f (g • x) = b
      rw [hf, hx', hg']
    · intro x hx y hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, ?_, hg⟩
      have hx' : f x = b := hx
      have hy' : f y = b := hy
      show g • b = b
      calc g • b = g • f x := by rw [hx']
        _ = f (g • x) := (hf g x).symm
        _ = f y := by rw [hg]
        _ = b := hy'
  · rintro ⟨H, hP, hC⟩
    obtain ⟨g, hg, hgx⟩ := hC (1/2) ⟨by norm_num, by norm_num⟩ (1/4) ⟨by norm_num, by norm_num⟩
    have h1 := hP g hg (1/8) ⟨by norm_num, by norm_num⟩
    have : g = -(1/4) := by linarith
    rcases h1 with ⟨h1, h2⟩
    rw [this] at h1
    norm_num at h1
