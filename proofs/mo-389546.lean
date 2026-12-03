import OMAStatements.S_mo_389546

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B L S hA hB hL hS hdeg f g
  let h0 : V → Fin 3 := fun v => if v ∈ L then f v else g v
  have two : ∀ x y : Fin 3, ∃ c : Fin 3, c ≠ x ∧ c ≠ y := by decide
  have hfree : ∀ v, ∃ c : Fin 3, v ∈ S → ∀ w, G.Adj v w → c ≠ h0 w := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨a, b, hab⟩ := hdeg v hv
      obtain ⟨c, h1, h2⟩ := two (h0 a) (h0 b)
      refine ⟨c, fun _ w hw => ?_⟩
      rcases hab w hw with rfl | rfl <;> assumption
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using hfree
  let h : V → Fin 3 := fun v => if v ∈ S then c v else h0 v
  refine ⟨SimpleGraph.Coloring.mk h ?_, ?_, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ S
    · have hw : w ∉ S := hS hvw hv
      simp only [h, hv, hw, if_true, if_false]
      exact hc v hv w hvw
    · by_cases hw : w ∈ S
      · simp only [h, hv, hw, if_true, if_false]
        exact (hc w hw v hvw.symm).symm
      · simp only [h, hv, hw, if_false]
        by_cases hvL : v ∈ L
        · have hwL := (hL hvw hv hw).1 hvL
          simp only [h0, hvL, hwL, if_true]
          exact f.valid hvw
        · have hwL : w ∉ L := fun hwL => hvL ((hL hvw hv hw).2 hwL)
          simp only [h0, hvL, hwL, if_false]
          exact g.valid hvw
  · intro v hv
    have := hA hv
    simp [SimpleGraph.Coloring.mk, h, h0, this.1, this.2]
  · intro v hv
    obtain ⟨hvL, hvS⟩ := hB hv
    have hvL' : v ∉ L := hvL
    simp [SimpleGraph.Coloring.mk, h, h0, hvL', hvS]
