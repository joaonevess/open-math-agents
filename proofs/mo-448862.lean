import OMAStatements.S_mo_448862

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev _ e N hN hpos
  have key : ∀ m, N m = ‖ev (e.symm m)‖ * N (e 1) := by
    intro m
    have hm : m = e.symm m • e 1 := by
      conv_lhs => rw [← e.apply_symm_apply m]
      conv_lhs => rw [← mul_one (e.symm m)]
      rw [← smul_eq_mul, map_smul]
    calc N m = N (e.symm m • e 1) := by rw [← hm]
      _ = ‖ev (e.symm m)‖ * N (e 1) := hN _ _
  have hfn : OMA.S_mo_448862.FiberNorm (fun z : ℂ => ‖z‖ * N (e 1)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact continuous_norm.mul continuous_const
    · intro z; exact mul_nonneg (norm_nonneg _) hpos.le
    · intro z
      simp [hpos.ne']
    · intro c z
      simp only [norm_mul]
      ring
    · intro z w
      have := norm_add_le z w
      nlinarith
  refine ⟨⟨fun z => ‖z‖ * N (e 1), ⟨hfn, fun m => (key m).symm⟩, ?_⟩, ?_⟩
  · rintro y ⟨_, hy⟩
    funext z
    have h1 := hy (e (algebraMap ℂ A z))
    have h2 : ev (e.symm (e (algebraMap ℂ A z))) = z := by
      simp
    rw [h2, key] at h1
    rw [h2] at h1
    exact h1
  · intro m
    rw [key m]
    simp [hpos.ne']
