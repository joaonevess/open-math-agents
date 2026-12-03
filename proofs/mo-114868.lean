import OMAStatements.S_mo_114868

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro X _ _ p hp η hη
  set K : Set X := {x | ∀ y, p y = 0 → η ≤ dist x y} with hKdef
  have hKc : IsClosed K := by
    have : K = ⋂ y ∈ {y | p y = 0}, {x | η ≤ dist x y} := by
      ext x; simp [hKdef]
    rw [this]
    refine isClosed_biInter fun y _ => ?_
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hKcpt : IsCompact K := hKc.isCompact
  have key : ∃ δ > 0, ∀ x ∈ K, δ ≤ ‖p x‖ := by
    by_cases hne : K.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hKcpt.exists_isMinOn hne (hp.norm.continuousOn)
      refine ⟨‖p x0‖, ?_, fun x hx => hmin hx⟩
      show 0 < ‖p x0‖
      rw [norm_pos_iff]
      intro h0
      have := hx0 x0 h0
      simp at this
      linarith
    · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨δ, hδ, hK⟩ := key
  refine ⟨δ, hδ, fun q hq hd x hx => ?_⟩
  by_contra hcon
  have hxK : x ∈ K := fun y hy => not_lt.1 fun h => hcon ⟨y, hy, h⟩
  have h1 := hK x hxK
  have h2 := hd x
  rw [hx, dist_zero_left] at h2
  linarith
