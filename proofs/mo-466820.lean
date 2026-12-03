import OMAStatements.S_mo_466820

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  intro X
  constructor
  · intro h
    refine ⟨X 1, fun t ht => ?_⟩
    have hg : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => t * X t) 0 s := by
      intro s hs
      have hs' : 0 < s := hs
      have h1 := (hasDerivAt_id s).mul (h s hs')
      have e : (0 : ℝ) = 1 * X s + s * (-X s / s) := by
        field_simp
        try ring
      rw [e]
      exact h1
    have hdiff : DifferentiableOn ℝ (fun t : ℝ => t * X t) (Set.Ioi 0) := fun s hs =>
      (hg s hs).differentiableAt.differentiableWithinAt
    have hder : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun t : ℝ => t * X t)) 0 := fun s hs => by
      simpa using (hg s hs).deriv
    have hconst := IsOpen.is_const_of_deriv_eq_zero (f := fun t : ℝ => t * X t) isOpen_Ioi
      isPreconnected_Ioi hdiff hder (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 one_pos)
    have h2 : t * X t = X 1 := by simpa using hconst
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    linarith
  · rintro ⟨c, hc⟩ t ht
    have h1 : HasDerivAt (fun s : ℝ => c / s) ((0 * t - c * 1) / t ^ 2) t :=
      (hasDerivAt_const t c).div (hasDerivAt_id t) ht.ne'
    have h2 : (fun s : ℝ => c / s) =ᶠ[nhds t] X := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hc s hs).symm
    have h3 := h1.congr_of_eventuallyEq h2.symm
    have e : -X t / t = (0 * t - c * 1) / t ^ 2 := by
      rw [hc t ht]
      field_simp
      try ring
    rw [e]
    exact h3
