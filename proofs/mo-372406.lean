import OMAStatements.S_mo_372406

theorem OMA.solution : type_of% @OMA.S_mo_372406.main := by
  refine ⟨fun y => (2 : ℕ) • y, ?_, ?_, ?_⟩
  · exact (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  · intro a b hab
    have hab' : |a - b| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one]; have := abs_le.mp hab; rw [abs_le]; constructor <;> linarith
    have h1 : dist (a : OMA.S_mo_372406.Circle) (b : OMA.S_mo_372406.Circle) = |a - b| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr hab']
    have h2 : dist ((2 : ℕ) • (a : OMA.S_mo_372406.Circle)) ((2 : ℕ) • (b : OMA.S_mo_372406.Circle)) =
        |2 * (a - b)| := by
      rw [dist_eq_norm, ← smul_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul]
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr]
      · simp
      · rw [abs_one]; have := abs_le.mp hab
        rw [abs_le]; simp; constructor <;> linarith
    show dist ((2 : ℕ) • (a : OMA.S_mo_372406.Circle)) ((2 : ℕ) • (b : OMA.S_mo_372406.Circle)) = _
    rw [h1, h2, abs_mul]; simp
  · intro x γ hγ hf h01
    have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
      AddCircle.isCoveringMap_coe (1 : ℝ)
    obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (γ 0)
    obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts ⟨γ, hγ⟩ e he.symm
    have hΓ' : ∀ t, ((Γ t : ℝ) : AddCircle (1 : ℝ)) = γ t := fun t => congrFun hΓ t
    have hg : ∀ t : unitInterval,
        (((2 * Γ t - (t : ℝ) : ℝ)) : AddCircle (1 : ℝ)) = (x0 : AddCircle (1 : ℝ)) := by
      intro t
      have h2 : (2 * Γ t : ℝ) = (2 : ℕ) • Γ t := by simp [nsmul_eq_mul]
      rw [AddCircle.coe_sub, h2, AddCircle.coe_nsmul, hΓ' t]
      have := hf t
      simp only at this
      rw [this]; abel
    have key := cov.const_of_comp (g := fun t : unitInterval => 2 * Γ t - (t : ℝ))
      (by fun_prop) (fun a a' => by rw [hg a, hg a']) 0 1
    have key2 : 2 * Γ 0 - 0 = 2 * Γ 1 - 1 := by simpa using key
    have hsub : ((Γ 1 - Γ 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hΓ' 1, hΓ' 0, h01, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hsub
    simp only [zsmul_eq_mul, mul_one] at hn
    have h3 : (2 * n : ℝ) = 1 := by linarith
    have h4 : (2 * n : ℤ) = 1 := by exact_mod_cast h3
    omega
