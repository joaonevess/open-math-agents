import OMAStatements.S_mo_386995

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  refine ⟨?_, ?_⟩
  · intro G H _ _ f
    have h1 : f 1 = 1 := by
      have : f 1 * f 1 = f 1 * 1 := by rw [← map_mul, mul_one, mul_one]
      exact mul_left_cancel this
    refine ⟨h1, fun x => ?_⟩
    have : f x * f x⁻¹ = f x * (f x)⁻¹ := by
      rw [← map_mul, mul_inv_cancel, h1, mul_inv_cancel]
    exact mul_left_cancel this
  · intro S _ _ hL hR
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := (hL a).2 a
    obtain ⟨f, hf⟩ := (hR a).2 a
    have he' : a * e = a := he
    have hf' : f * a = a := hf
    have hre : ∀ x, x * e = x := by
      intro x
      obtain ⟨y, hy⟩ := (hR a).2 x
      have hy' : y * a = x := hy
      rw [← hy', mul_assoc, he']
    have hlf : ∀ x, f * x = x := by
      intro x
      obtain ⟨y, hy⟩ := (hL a).2 x
      have hy' : a * y = x := hy
      rw [← hy', ← mul_assoc, hf']
    have hef : e = f := by
      have h1 := hlf e
      have h2 := hre f
      rw [h1] at h2
      exact h2
    subst hef
    refine ⟨e, fun x => ⟨hlf x, hre x⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := (hL x).2 e
    obtain ⟨z, hz⟩ := (hR x).2 e
    have hy' : x * y = e := hy
    have hz' : z * x = e := hz
    refine ⟨y, hy', ?_⟩
    have : y = z := by
      calc y = e * y := (hlf y).symm
        _ = (z * x) * y := by rw [hz']
        _ = z * (x * y) := mul_assoc _ _ _
        _ = z * e := by rw [hy']
        _ = z := hre z
    rw [this]; exact hz'
