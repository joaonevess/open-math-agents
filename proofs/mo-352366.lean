import OMAStatements.S_mo_352366

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  classical
  let G : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => WithLp.toLp 2 (OMA.S_mo_352366.grad src tgt φ)
      map_add' := by intro a b; ext e; simp [OMA.S_mo_352366.grad]; ring
      map_smul' := by intro c a; ext e; simp [OMA.S_mo_352366.grad]; ring }
  let K : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.range G
  let x : EuclideanSpace ℝ E := WithLp.toLp 2 w
  let P : EuclideanSpace ℝ E := K.starProjection x
  have hP : P ∈ K := K.starProjection_apply_mem x
  have hu : x - P ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  refine ⟨fun e => w e - P e, fun e => P e, ?_, ?_, ?_⟩
  · intro z
    have hm : G (fun y => if y = z then 1 else 0) ∈ K := LinearMap.mem_range.mpr ⟨_, rfl⟩
    have h := Submodule.inner_right_of_mem_orthogonal hm hu
    rw [PiLp.inner_apply] at h
    simp [G, OMA.S_mo_352366.grad, x] at h
    unfold OMA.S_mo_352366.div
    simp [mul_sub, Finset.sum_sub_distrib] at h ⊢
    exact h
  · obtain ⟨φ, hφ⟩ := hP
    refine ⟨φ, ?_⟩
    funext e
    have := congrArg (fun q : EuclideanSpace ℝ E => q e) hφ
    simpa [G, OMA.S_mo_352366.grad] using this.symm
  · funext e; simp
