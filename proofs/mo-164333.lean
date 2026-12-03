import OMAStatements.S_mo_164333

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf h3 x
  have hdense : DenseRange (Int.cast : ℤ → ℤ_[2]) := PadicInt.denseRange_intCast
  have hlin : (f : ℤ_[2] → ℤ_[2]) = fun x => x * f 1 := by
    apply hdense.equalizer hf (continuous_id.mul continuous_const)
    funext n
    show f (n : ℤ_[2]) = (n : ℤ_[2]) * f 1
    calc f (n : ℤ_[2]) = f (n • (1 : ℤ_[2])) := by simp
      _ = n • f 1 := map_zsmul f n 1
      _ = (n : ℤ_[2]) * f 1 := zsmul_eq_mul _ _
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[2], ∀ x, f x = x * u := ⟨f 1, fun x => congrFun hlin x⟩
  have h1 := h3 1
  simp only [hu, one_mul] at h1
  have hq : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination h1
  have hne : u ^ 2 + u + 1 ≠ 0 := by
    intro h
    have h2 := congrArg (PadicInt.toZMod (p := 2)) h
    simp only [map_add, map_pow, map_one, map_zero] at h2
    have key : ∀ a : ZMod 2, a ^ 2 + a + 1 ≠ 0 := by decide
    exact key _ h2
  have hu1 : u = 1 := by
    rcases mul_eq_zero.1 hq with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hne
  rw [hu, hu1, mul_one]
