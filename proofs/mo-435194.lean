import OMAStatements.S_mo_435194

theorem OMA.solution : type_of% @OMA.S_mo_435194.main := by
  intro n H _ _ ρ _
  have : Invertible (Nat.card H : ℝ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have hd := Representation.card_inv_mul_sum_char_eq_finrank ρ
  refine ⟨Module.finrank ℝ ρ.invariants, hd.symm, ?_⟩
  let L : ρ.invariants ≃L[ℝ] (Fin (Module.finrank ℝ ρ.invariants) → ℝ) :=
    (LinearEquiv.ofFinrankEq ρ.invariants _ (by simp)).toContinuousLinearEquiv
  let s : Set ρ.invariants := Metric.closedBall 0 1
  have hs_c : Convex ℝ s := convex_closedBall _ _
  have hs_cpt : IsCompact s := isCompact_closedBall _ _
  have ht_cpt : IsCompact (L '' s) := hs_cpt.image L.continuous
  have ht_c : Convex ℝ (L '' s) := hs_c.linear_image L.toLinearEquiv.toLinearMap
  have ht_ne : (interior (L '' s)).Nonempty := by
    have h0 : (0 : ρ.invariants) ∈ interior s :=
      Metric.ball_subset_interior_closedBall (by simp)
    exact ⟨L 0, L.toHomeomorph.isOpenMap.image_interior_subset s ⟨0, h0, rfl⟩⟩
  obtain ⟨h, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall ht_c ht_ne ht_cpt.isBounded
  rw [ht_cpt.isClosed.closure_eq] at hcl
  let e : ρ.invariants ≃ₜ (Fin (Module.finrank ℝ ρ.invariants) → ℝ) := L.toHomeomorph.trans h
  have he : e '' s = Metric.closedBall 0 1 := by
    show (fun x => h (L x)) '' s = _
    rw [← Set.image_image]
    exact hcl
  exact ⟨(e.image s).trans (Homeomorph.setCongr he)⟩
